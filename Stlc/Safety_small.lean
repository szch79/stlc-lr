import Stlc.Stlc
import Stlc.Context
import Stlc.Typing
import Stlc.Semantics
import Stlc.OpenClosing
import Stlc.MultiSubst

open Tm
open Ty
open Cx
open Cbv

/-
Remark: should I use ≡ or ⇒ when writing the textual definition?
  To be safe, I'm just using ≜.
  We can read the definitions as "implies", but this is not the material implication
  I suppose, so ⇒ is likely to be invalid.
-/

/--
Irreducibility

  irred t ≜ ∄ t'. t ⟶ t'
-/
@[simp] def irred (t : Tm) : Prop := ¬ (∃ t' : Tm, t ⟶ t')

/--
Type Safety (acutally just the progress theorem)

  safe t ≜ ∀ t'. (t ⟶* t') ⇒ val t' ∨ ∃ t''. t' ⟶ t''
-/
@[simp]
def safe (t : Tm) : Prop :=
  ∀ t', (t ⟶* t') → value t' ∨ ∃ t'', t' ⟶ t''


/-! # Logical Relations -/

mutual

/-
The lc presupposition on E and V relations:
- For V relations, trivial from `value_regular` and `V_rel_value`
- For E_rel, trivial from `cbv_star_regular`
-/

/-
Well-Behaved Expressions

If a term is a well-behaved expression, then it must evaluate to a
well-behaved value.  Also, we presuppose that t is a well-formed term, meaning
that it is locally closed, but we won't need to write it explicitly, since
it is admissible from `cbv_star_regular`.
-/
@[simp]
def Ty.E_rel (τ : Ty) : Set Tm :=
  { t | ∀ t', closed t ∧ (t ⟶* t' ∧ irred t') → t' ∈ τ.V_rel }

/-
Well-Behaved Values

If a term is a well-behaved value of type
- Bool: then it is either `T` or `F`;
- τ₁ → τ₂: then the term must be of form `λ τ. t'`, where given a well-behaved
           value `v` of type τ₁, `open₀ v t'` is a well-behaved expression of
           type τ₂.

The presupposition is that t is a well-formed term for the arrow case, meaning
that it is a locally closed lambda.  This is crucial and is used in the proof
of `V_rel_value`.
-/
@[simp]
def Ty.V_rel : Ty → Set Tm
  | .bool => { ⟪ true ⟫, ⟪ false ⟫ }
  | .arr τ₁ τ₂ =>
    { t | lc t ∧ closed t ∧
          ∃ t', (t = .abs τ₁ t') ∧
            ∀ v, v ∈ τ₁.V_rel → (open₀ v t') ∈ τ₂.E_rel }

end

notation "𝒱⟦" τ "⟧" => V_rel τ
notation "ℰ⟦" τ "⟧" => E_rel τ


/--
Well-Behaved Multi-Substitutions

         γ ∈ 𝒢⟦∅⟧ ≜ γ = ∅ₛ
  γ ∈ 𝒢⟦Γ, x : τ⟧ ≜ ∃ γ' v. γ = γ'[x ↦ v] ∧ γ' ∈ 𝒢⟦Γ⟧ ∧ v ∈ 𝒱⟦τ⟧

With context well-formedness as presupposition.
-/
@[simp]
def Cx.G_rel : (Γ : Cx_wf) → Set (multi_subst Γ)
  | ⟨[], _⟩ => { empty_multi_subst }
  | ⟨(x ∶ τ) :: Γ', ok_Γ⟩ =>
    { γ | let temp : ok Γ' ∧ x ∉ dom Γ' := by
            cases ok_Γ with
            | cons ok_Γ' x_notin_Γ' => exact ⟨ok_Γ', x_notin_Γ'⟩
          ∃ γ' v, γ = γ'[⟨x, temp.2⟩ ↦ v : τ]
            ∧ γ' ∈ G_rel ⟨Γ', temp.1⟩ ∧ v ∈ 𝒱⟦τ⟧ }

def Cx.GG_rel : (Γ : Cx) → Set (multi_subst Γ)
  | _ => sorry

notation "𝒢⟦" Γ "⟧" => G_rel Γ

-- @[simp]
-- def Cx.G_rel : (Γ : Cx_wf) → (γ : multi_subst Γ) → Prop
--   | ⟨[], _⟩, γ => γ = ∅ₛ
--   | ⟨(x ∶ τ) :: Γ', ok_Γ⟩, γ =>
--     have ⟨ok_Γ', x_notin_Γ'⟩ : ok Γ' ∧ x ∉ dom Γ' := by
--       cases ok_Γ with
--       | cons h₁ h₂ => exact ⟨h₁, h₂⟩
--     ∃ (γ' : multi_subst ⟨Γ', ok_Γ'⟩), ∃ v, γ = γ'[⟨x, x_notin_Γ'⟩ ↦ v : τ]
--      ∧ τ.V_rel v
--      ∧ G_rel ⟨Γ', ok_Γ'⟩ γ'

/--
A term that is in the V relation (meaning that it is a well-behaved value)
should be a value.
-/
lemma V_rel_value : t ∈ 𝒱⟦τ⟧ → value t := by
  intro h
  induction τ with
  | bool =>
    rw [V_rel] at h
    rcases h with rfl | rfl <;> constructor
  | arr τ₁ τ₂ ih₁ ih₂ =>
    unfold V_rel at h
    obtain ⟨h_lc_t, _, t', h_eq_abs, h_vrel⟩ := h
    rw [h_eq_abs] at h_lc_t ⊢
    apply value.abs
    rwa [lc_abs_iff_body] at h_lc_t


/-! # Type Safety Proof -/

/--
Semantic Type Safety of Open Terms

  Γ ⊨ t : τ ≜ ∀ γ ∈ 𝒢⟦Γ⟧. γ̂(t) ∈ ℰ⟦τ⟧
-/
@[simp]
def stsot (Γ : Cx_wf) (t : Tm) (τ : Ty) : Prop :=
  ∀ γ, γ ∈ 𝒢⟦Γ⟧ → γ̂(t) ∈ ℰ⟦τ⟧
notation Γ " ⊨ " t " : " τ => stsot Γ t τ


/-
Note that this is only saying that `t` is well-formed, but it can definitely be
an open term, since Γ need not be empty.
-/
-- lemma typing_regular : (Γ ⊢ t : τ) → lc t := sorry

/--
The definition of E relation

  { t | ∀ t', (t ⟶* t' ∧ irred t') → t' ∈ τ.V_rel }

only implies that for t ∈ ℰ⟦τ⟧, then if such t' exists, it has the following
property.  However, we are not guaranteed that such t' must exist, and therefore
we are not able to destruct the universal quantification in the inductive cases
of the type safety proof.

Meaning that, we need the strong normalization theorem to get the existence of
such a t'.  The way Josh defines his E relation is clever and has the
information baked in:

```
def Ty.erel (t : Ty) (e : Tm 0) :=
  ∃ res,
    t.vrel res ∧ e.eval res
```

He directly asserts the existence of such a result, for a `Tm 0` term (i.e.,
closed term).
-/
theorem normalization : (⬝ ⊢ t : τ) → ∃ v, t ⟶* v ∧ value v := by
  sorry -- Out of scope, not gonna prove it :)

lemma value_irred : value t → irred t := by
  intro h_val
  cases h_val <;> {
    unfold irred
    intro ⟨t', h_step⟩
    cases h_step
  }

lemma irred_reds_refl : irred t → t ⟶* t' → t = t' := by
  intro h_irred h_steps
  cases h_steps with
  | refl => trivial
  | trans h_step h_steps =>
    rename_i t'
    exfalso
    apply h_irred
    exact ⟨t', h_step⟩

lemma V_rel_irred : t ∈ 𝒱⟦τ⟧ → irred t := by
  intro h_vrel
  exact value_irred (V_rel_value h_vrel)


lemma reds_trans : t ⟶* t' ∧ t' ⟶* t'' → t ⟶* t'' := sorry

/--
Need this lemma to rewrite proof goals for "stepping".
-/
lemma please_save_me_QAQ : (t ⟶* t') →
  (t ⟶* t'' ∧ irred t'' ↔ (t' ⟶* t'' ∧ irred t'')) := by
  intro h_steps₁
  constructor
  · rintro ⟨h_steps₂, h_irred⟩
    obtain ⟨res, ⟨h_res₁, h_res₂⟩⟩ := beta_confluence ⟨h_steps₁, h_steps₂⟩
    suffices h_q : t'' = res
    · subst h_q
      constructor <;> assumption
    · apply irred_reds_refl h_irred h_res₂
  · intro ⟨h_steps₂, h_irred⟩
    constructor
    · apply reds_trans ⟨h_steps₁, h_steps₂⟩
    · assumption


/-! # Aux Lemmas -/

lemma pair_in_context_dom  : (x, τ) ∈ Γ → x ∈ dom Γ := by
  intro h_in_Γ
  induction Γ with
  | nil => cases h_in_Γ
  | cons pair Γ' ih =>
    cases h_in_Γ with
    | head => simp
    | tail _ h_in_Γ' =>
      simp
      right
      exact ih h_in_Γ'

lemma G_rel_subst_value :
  γ ∈ 𝒢⟦Γ⟧ → (x ∶ τ) ∈ Γ.val → γ̂(.fvar x) ∈ 𝒱⟦τ⟧ := by
  intro h_γ_grel h_x_in_Γ
  obtain ⟨Γ_v, ok_Γ⟩ := Γ
  induction Γ_v with
  | nil => cases h_x_in_Γ
  | cons pair Γ_v' ih =>
    cases h_x_in_Γ with
    | head =>
      rw [G_rel, Set.mem_setOf_eq] at h_γ_grel
      obtain ⟨γ', v, h⟩ := h_γ_grel
      simp_all
    | tail _ h_x_in_Γ_v' =>
      obtain ⟨x', τ'⟩ := pair
      rw [G_rel, Set.mem_setOf_eq] at h_γ_grel
      obtain ⟨γ', v, h_extend, h_γ'_grel, h_v_vrel⟩ := h_γ_grel

      have ok_Γ' : ok Γ_v' := by
        cases ok_Γ with
        | cons h _ => exact h
      suffices h_q : γ̂(fvar x) = γ'̂(fvar x)
      · rw [h_q]
        exact ih ok_Γ' h_γ'_grel h_x_in_Γ_v'

      rw [h_extend]
      have h_x_neq_x' : x ≠ x' := by
        cases ok_Γ with
        | cons _ h_x'_notin_dom_Γ_v' =>
          intro h_x_eq_x'
          have := pair_in_context_dom h_x_in_Γ_v'
          rw [h_x_eq_x'] at this
          contradiction
      simp [h_x_neq_x']

-- typing-abs-intro:

-- x ∈ ̸ fv(t) ∪ dom(E) { E, x : T 1 ⊢ t x : T2

-- ⇒ → T

lemma typing_abs_intro :
  (x ∉ fv t ∪ dom Γ ∧
   ((x ∶ τ₁) :: Γ) ⊢ (v_open₀ x t) : τ₂) →
  Γ ⊢ (.abs τ₁ t) : (.arr τ₁ τ₂) := by
  rintro ⟨h_ex_x, h_ty_body⟩

  sorry

/--
REVIEW
To prove this lemma, we might need to change the definition of TYPING-ABS
back to the cofinite rule.
-/
lemma V_rel_well_typed : t ∈ 𝒱⟦τ⟧ → ⬝ ⊢ t : τ := by
  intro h_t_vrel
  induction τ with
  | bool =>
    simp at h_t_vrel
    cases h_t_vrel <;> {
      subst_eqs
      (first | apply typing.T | apply typing.F)
      exact ok.nil
    }
  | arr τ₁ τ₂ =>
    unfold V_rel at h_t_vrel
    simp [Set.mem_setOf_eq] at h_t_vrel
    obtain ⟨h_lc, h_closed, b, h_eq, h⟩ := h_t_vrel
    subst h_eq
    obtain ⟨x, hx⟩ := pick_fresh (fv b)
    apply typing_abs_intro
    constructor
    · simp
      exact hx
    · have temp : body b := lc_abs_iff_body.mp h_lc
      simp at temp
      sorry

  --   unfold V_rel at h_t_vrel
  --   simp [Set.mem_setOf_eq] at h_t_vrel
  --   obtain ⟨h_lc, h_closed, b, h_eq, h⟩ := h_t_vrel
  --   subst h_eq
  --   have x : {x // x ∉ dom ⬝} := by
  --     -- obtain ⟨x, hx⟩ := pick_fresh ∅
  --     sorry
  --     -- obtain h := pick_fresh ∅
  --     -- let x := Classical.choose h
  --     -- have hx : x ∉ ∅ := Classical.choose_spec h


  --     -- exact pick_fresh ∅
  --     -- sorry
  --   apply typing.abs x
  --   · sorry
  --   · sorry

  --   -- Now the universal rule is hitting us back.

  -- -- | abs {Γ : Cx_wf} : ∀ (x : {x // x ∉ dom Γ}),
  -- --     x.1 ∉ Tm.fv t →
  -- --     typing ⟨(x ∶ τ₁) :: Γ, ok.cons Γ.2 x.2⟩ (Tm.v_open₀ x t) τ₂ →
  -- --     typing Γ (.abs τ₁ t) (.arr τ₁ τ₂)

  --   -- sorry

/--
If a term is well-typed under context Γ, then the result from applying a well-
behaved substitution of Γ to it should be well-typed under the empty typing
context.
-/
lemma G_rel_subst_well_typed : (Γ ⊢ t : τ) →
  ∀ γ ∈ 𝒢⟦Γ⟧, ⬝ ⊢ γ̂(t) : τ := by
  intro h_ty γ h_γ_grel
  induction h_ty with
  | T | F =>
    rw [multi_subst_func]
    first | apply typing.T | apply typing.F
    sorry
  | var h_pair_in_Γ =>
    clear Γ t τ
    rename_i Γ x τ _
    have h_subst_t_vrel := G_rel_subst_value h_γ_grel h_pair_in_Γ
    exact V_rel_well_typed h_subst_t_vrel
  | _ => sorry

lemma extend_empty_subst : ∅ₛ[x ↦ u : τ]̂(t) = [u//x](t) := by
  induction t with
  | T | F | bvar => simp
  | fvar x' =>
    by_cases h : x' = x
    · subst h
      simp
    · simp_all
      intro h_eq
      exfalso
      exact h h_eq.symm
  | abs _ _ ih =>
    simp
    exact ih
  | app _ _ ih₁ ih₂ =>
    simp
    exact ⟨ih₁, ih₂⟩
  | ite _ _ _ ih₁ ih₂ ih₃ =>
    simp
    exact ⟨ih₁, ih₂, ih₃⟩

/--
If a term t is well-typed under the typing context Γ, then dom Γ must contain
all free variables in t.

The closedness of terms that are well-typed under the empty context is an
easy corollary from this lemma.
-/
lemma typing_closed : (Γ ⊢ t : τ) → fv t ⊆ dom Γ := by
  intro h_ty
  induction h_ty with
  | T | F => simp
  | var ih =>
    simp
    exact pair_in_context_dom ih
  | app _ _ ih₁ ih₂ =>
    exact Finset.union_subset ih₁ ih₂
  | ite _ _ _ ih₁ ih₂ ih₃ =>
    have := Finset.union_subset ih₁ ih₂
    exact Finset.union_subset this ih₃
  | abs x h_x_notin_t h_ty_body ih =>
    clear Γ t τ
    rename_i t τ₁ τ₂ Γ
    unfold fv

    rw [dom] at ih
    rw [←close_open_var h_x_notin_t]
    rw [close_var_fv]

    intro y hy
    have ⟨h_in, h_neq⟩ := Finset.mem_sdiff.mp hy
    have h_union := ih h_in
    simp_all

/--
All assignment terms in a well-behaved multi-substitution are locall-closed,
since it must be a capture-avoiding substitution.
-/
lemma G_rel_lc : γ ∈ 𝒢⟦Γ⟧ →
  lc (γ x) := by
  intro h_γ_grel
  obtain ⟨Γ_v, ok_Γ⟩ := Γ
  induction Γ_v with
  | nil =>
    cases x.2
  | cons pair Γ_v' ih =>
    obtain ⟨y, τ'⟩ := pair
    rw [G_rel, Set.mem_setOf_eq] at h_γ_grel
    obtain ⟨γ', v, h_extend, h_γ'_grel, h_v_vrel⟩ := h_γ_grel
    have ok_Γ' : ok Γ_v' := by
      cases ok_Γ with
      | cons h _ => exact h

    by_cases h : x = y
    · have : γ x = v := by
        simp_all
      rw [this]
      exact value_regular (V_rel_value h_v_vrel)
    · have h_x_in_Γ_v' : x.1 ∈ dom Γ_v' := by
        have h_x_in_Γ_v := x.2
        unfold dom at h_x_in_Γ_v
        cases Finset.mem_union.mp h_x_in_Γ_v
        · simp_all
        · assumption

      let x' : {x // x ∈ dom Γ_v'} := ⟨x.1, h_x_in_Γ_v'⟩
      have h_lc_γ'_x' := ih ok_Γ' (x := x') h_γ'_grel
      have h_eq : γ x = γ' x' := by
        rw [h_extend]
        simp [extend_multi_subst, h]
        rfl

      rw [h_eq]
      exact h_lc_γ'_x'

lemma G_rel_multi_subst_open {Γ : Cx_wf} {γ : multi_subst Γ} :
  γ ∈ 𝒢⟦Γ⟧ → γ̂(open₀ u t) = open₀ γ̂(u) γ̂(t) := by
  unfold open₀
  generalize 0 = k
  revert k
  induction t with
  | T | F | app | ite | abs => simp_all
  | bvar i =>
    simp; intros; split_ifs <;> simp
  | fvar y =>
    simp only [multi_subst_func, opening]
    split
    · intro k h_γ_grel
      rename_i hy
      have h_lc : lc (γ ⟨y, hy⟩) := G_rel_lc h_γ_grel
      rw [open_rec_lc (v := γ̂(u)) h_lc k]
    · simp

/--
Substituting a closed term does nothing, since there's no free variable in it.
-/
lemma multi_subst_closed : closed t → γ̂(t) = t := by
  intro h_closed
  induction t with
  | T | F | bvar => simp
  | fvar x =>
    exfalso
    simp [closed] at h_closed
  | abs _ _ ih=>
    simp
    exact ih h_closed
  | app _ _ ih₁ ih₂ =>
    simp [closed] at h_closed ⊢
    exact ⟨ih₁ h_closed.1, ih₂ h_closed.2⟩
  | ite _ _ _ ih₁ ih₂ ih₃ =>
    simp [closed] at h_closed ⊢
    obtain ⟨h₁, h₂, h₃⟩ := h_closed
    exact ⟨ih₁ h₁, ih₂ h₂, ih₃ h₃⟩

lemma multi_subst_subst {Γ : Cx_wf} :
  ∀ (γ : multi_subst Γ) (x : {x // x ∉ dom Γ.1}),
    γ[x ↦ u : τ]̂(t) = γ̂([u//x.1](t)) := by
  obtain ⟨v_Γ, p_Γ⟩ := Γ
  rintro γ ⟨v_x, p_x⟩
  induction t with
  | T | F | bvar => simp
  | _ => sorry

lemma V_rel_closed : t ∈ 𝒱⟦τ⟧ → closed t := by
  intro h
  induction τ with
  | bool =>
    rw [V_rel] at h
    rcases h with rfl | rfl <;> trivial
  | arr τ₁ τ₂ ih₁ ih₂ =>
    unfold V_rel at h
    obtain ⟨_, h_closed, _, _⟩ := h
    exact h_closed

lemma subst_lemma {γ : multi_subst Γ} {x : {x // x ∉ dom Γ}} :
  γ ∈ 𝒢⟦Γ⟧ ∧ x # t ∧ v ∈ 𝒱⟦τ⟧ →
  open₀ v γ̂(t) = γ[x ↦ v : τ]̂(v_open₀ x t) := by
  rintro ⟨h_γ_grel, h_fresh, h_v_vrel⟩
  obtain ⟨Γ_v, ok_Γ⟩ := Γ
  cases Γ_v with
  | nil =>
    simp_all [-v_open₀, -open₀, extend_empty_subst]
    apply subst_intro h_fresh
  | cons pair Γ_v' =>
    have h_lhs : open₀ v γ̂(t) = γ̂(open₀ v t) := by
      rw [G_rel_multi_subst_open h_γ_grel]
      -- This line states that all assignment terms in a well-behaved multi-
      -- substitution are closed terms.  We are proving it for the new mapping
      -- value `v` here.
      have : γ̂(v) = v := multi_subst_closed (V_rel_closed h_v_vrel)
      rw [this]
    rw [h_lhs]
    rw [multi_subst_subst]

    have h_open_vopen := subst_intro h_fresh (u := v)
    exact congr_arg (multi_subst_func γ) h_open_vopen


/-! # Silly Lemmas Thanks to Small-Step Semantics -/

lemma ite_reds : lc (.ite t₁ t₂ t₃) ∧ t₁ ⟶* t₁' →
  (.ite t₁ t₂ t₃) ⟶* (.ite t₁' t₂ t₃) := by
  rintro ⟨h_lc, h_t₁_t₁'⟩
  sorry

lemma ite_reds_true : lc (.ite T t₂ t₃) →
  (.ite T t₂ t₃) ⟶* t₂ := by
  intro h_lc
  cases h_lc
  rename_i _ h_lc₂ h_lc₃
  apply star.trans
  · apply Cbv.ite_true h_lc₂ h_lc₃
  · apply star.refl h_lc₂

lemma ite_reds_false : lc (.ite F t₂ t₃) →
  (.ite F t₂ t₃) ⟶* t₃ := by
  intro h_lc
  cases h_lc
  rename_i _ h_lc₂ h_lc₃
  apply star.trans
  · apply Cbv.ite_false h_lc₂ h_lc₃
  · apply star.refl h_lc₃

lemma abs_reds : lc (.abs τ t) →
  (.abs τ t) ⟶* (.abs τ t) := by
  intro h_lc
  apply star.refl
  assumption


/--
Lemma of Fundamental Property

A term `t` that is syntactically well-typed under the typing context `Γ` is also
semantically well-typed under `Γ`.  If Γ ⊢ t : τ, then Γ ⊨ t : τ.
-/
lemma fundamental_property : (Γ ⊢ t : τ) → (Γ ⊨ t : τ) := by
  intro h_syn
  unfold stsot
  intro γ h_γ_grel

  -- REVIEW very annoying nit: the Γ outside the induction remains alive and
  -- shadows the real Γ we want to work on.  This forces me to have `clear Γ`
  -- as the first line of all inductive cases.
  induction h_syn with
  | T | F =>
    first | rw [subst_T] | rw [subst_F]
    unfold E_rel
    rintro t' ⟨_, h_steps, _⟩
    cases h_steps with
    | refl => simp
    | trans => contradiction
  | ite h_syn₁ h_syn₂ h_syn₃ ih₁ ih₂ ih₃ =>
    clear Γ t τ
    rename_i Γ t₁ t₂ τ t₃

    specialize (ih₁ γ h_γ_grel)
    specialize (ih₂ γ h_γ_grel)
    specialize (ih₃ γ h_γ_grel)
    simp [-irred, -V_rel, -closed] at ih₁

    have h_ty₁ : ⬝ ⊢ γ̂(t₁) : Ty.bool := G_rel_subst_well_typed h_syn₁ γ h_γ_grel
    obtain ⟨t₁', h_val_t₁'⟩ := normalization h_ty₁
    have h_ty₂ : ⬝ ⊢ γ̂(t₂) : τ := G_rel_subst_well_typed h_syn₂ γ h_γ_grel
    obtain ⟨t₂', h_val_t₂'⟩ := normalization h_ty₂

    have h_closed_t₁ : closed γ̂(t₁) := by
      have : fv γ̂(t₁) ⊆ dom ⬝ := typing_closed h_ty₁
      simp_all

    have h_t₁_T_or_F := ih₁ t₁' h_closed_t₁ h_val_t₁'.1 (value_irred h_val_t₁'.2)
    simp at h_t₁_T_or_F
    rcases h_t₁_T_or_F with h_t₁'_T | h_t₁'_F
    · rw [h_t₁'_T] at h_val_t₁'
      simp only [E_rel, multi_subst_func, Set.mem_setOf_eq]
      intro t'
      suffices h_steps : γ̂(t₁).ite γ̂(t₂) γ̂(t₃) ⟶* γ̂(t₂)
      · rw [please_save_me_QAQ h_steps (t'' := t')]
        simp_all

      have h_lc₁ := (typing_regular h_syn₁).1
      have h_lc₂ := typing_regular h_syn₂
      have h_lc₃ := typing_regular h_syn₃

      have h_γ_lc := multi_subst_lc γ (lc.ite h_lc₁ h_lc₂ h_lc₃)
      have h_steps_g := ite_reds ⟨h_γ_lc, h_val_t₁'.1⟩
      have h_steps_thn : T.ite γ̂(t₂) γ̂(t₃) ⟶* γ̂(t₂) :=
        ite_reds_true (lc.ite lc.T
                              (multi_subst_lc γ h_lc₂)
                              (multi_subst_lc γ h_lc₃))
      exact reds_trans ⟨h_steps_g, h_steps_thn⟩
    · rw [h_t₁'_F] at h_val_t₁'
      simp only [E_rel, multi_subst_func, Set.mem_setOf_eq]
      intro t'
      suffices h_steps : γ̂(t₁).ite γ̂(t₂) γ̂(t₃) ⟶* γ̂(t₃)
      · rw [please_save_me_QAQ h_steps (t'' := t')]
        simp_all

      have h_lc₁ := typing_regular h_syn₁
      have h_lc₂ := typing_regular h_syn₂
      have h_lc₃ := typing_regular h_syn₃

      have h_γ_lc := multi_subst_lc γ (lc.ite h_lc₁ h_lc₂ h_lc₃)
      have h_steps_g := ite_reds ⟨h_γ_lc, h_val_t₁'.1⟩

      have h_steps_els : F.ite γ̂(t₂) γ̂(t₃) ⟶* γ̂(t₃) :=
        ite_reds_false (lc.ite lc.F
                              (multi_subst_lc γ h_lc₂)
                              (multi_subst_lc γ h_lc₃))
      exact reds_trans ⟨h_steps_g, h_steps_els⟩
  | var h_x_in_Γ =>
    clear Γ t τ
    rename_i Γ x τ
    suffices h_q : γ̂(.fvar x) ∈ 𝒱⟦τ⟧
    · simp only [E_rel, Set.mem_setOf_eq]
      rintro t' ⟨_, h_steps, _⟩
      have := irred_reds_refl (V_rel_irred h_q) h_steps
      subst this
      exact h_q
    exact G_rel_subst_value h_γ_grel h_x_in_Γ
  | abs x h_x_notin_b h_syn_body ih =>
    clear Γ t τ
    rename_i b τ₁ τ₂ Γ

    simp [-irred, -V_rel, -and_imp]
    rintro t' ⟨h_closed, h_steps, _⟩

    have h_t'_eq_abs : t' = (.abs τ₁ γ̂(b)) := by
      cases h_steps <;> trivial
    subst h_t'_eq_abs

    simp only [V_rel, Set.mem_setOf_eq]
    constructor
    · exact (cbv_star_regular h_steps).1
    · constructor
      · exact h_closed
      · exists γ̂(b)
        simp only [true_and]
        intro v h_v_vrel

        rw [subst_lemma (τ := τ₁) (x := ⟨x.1, x.2⟩)
                        ⟨h_γ_grel, h_x_notin_b, h_v_vrel⟩]
        suffices h_q : γ[x ↦ v : τ₁] ∈ 𝒢⟦⟨(x.1, τ₁) :: Γ.1, ok.cons Γ.2 x.2⟩⟧
        · exact ih γ[x ↦ v : τ₁] h_q
        simp only [G_rel, Set.mem_setOf_eq]
        exists γ; exists v
  | app => sorry

/--
Lemma A (Corollary of Fundamental Property)

A term `t` that is syntactically well-typed under the empty typing context `∅`
is also semantically well-typed under `∅`.  If ∅ ⊢ t : τ, then ∅ ⊨ t : τ.
-/
lemma A : (⬝ ⊢ t : τ) → (⬝ ⊨ t : τ) := by
  exact fundamental_property (Γ := ⬝)

/--
Lemma B (Adequacy)

Semantically well-typed closed terms are safe.  If t is closed and ⬝ ⊨ t : τ,
then safe(t).
-/
lemma B : closed t ∧ (⬝ ⊨ t : τ) → safe t := by
  rintro ⟨h_closed, h_sem⟩
  simp [-irred, -and_imp] at h_sem
  unfold safe
  intro t' h_steps
  by_cases h_irred : irred t'
  · left
    have h_v : t' ∈ 𝒱⟦τ⟧ := h_sem t' ⟨h_closed, h_steps, h_irred⟩
    exact V_rel_value h_v
  · right
    simp at h_irred
    assumption


/--
Type Safety

If ∅ ⊢ t : τ, then safe t.
-/
theorem type_safety : (⬝ ⊢ t : τ) → safe t := by
  intro h_syn
  have h_sem := A h_syn
  have h_closed : closed t := by
    have := typing_closed h_syn
    simp_all
  exact B ⟨h_closed, h_sem⟩


/-!
# Discussion on Term Closedness

Technically, the only place that forces closedness is that all assignment terms
in a multi-subsitution must be closed.  However, there are two ways of
representing this:

1. Only take closed terms when extending a multi-substitution, meaning that
each multi-substitution is a closing substitution;
2. Allow any terms in a multi-substitution, but then at the G relation, we
saying that those who have open assignment terms are not well-behaved.

We opt for the second solution for the following consideration:

The singleton substitution does not require term closedness either, and this
is indeed the textbook  definition of "substitution functions".  The closedness
property of assignment terms is admissible from the CBV semantics (and the G
relation, if the V relation has the closedness guard).

In Amal's original definition, multi-substitutions are closing substitutions,
but V relation and E relation don't require closedness.  This definition is
sufficient for the purpose of proving semantic type safety:

- All terms that are well-typed are obviously closed (by `typing_closed`);
- Despite that the G relation doesn't force closedness (since the V relation
doesn't), we have it in the definition of multi-substitutions.
-/


mutual
def Ty.open_E_rel (τ : Ty) : Set Tm :=
  { t | ∀ t', (t ⟶* t' ∧ irred t') → t' ∈ τ.open_V_rel }
def Ty.open_V_rel : Ty → Set Tm
  | .bool => { ⟪ true ⟫, ⟪ false ⟫ }
  | .arr τ₁ τ₂ =>
    { t | lc t ∧
          ∃ t', (t = .abs τ₁ t') ∧
            ∀ v, v ∈ τ₁.open_V_rel → (open₀ v t') ∈ τ₂.open_E_rel }
end

/--
An example that the V relation (without closedness guard) accepts open terms.
-/
example : ⟪λ Bool. if true then true else #0⟫ ∈ open_V_rel (.arr bool bool) := by
  simp [-irred, -and_imp, open_V_rel]
  constructor
  · apply lc.abs (L := ∅)
    intro x hx
    simp
    apply lc.ite lc.T lc.T lc.var
  · have h_lc : lc (.ite T T (.fvar 0)) := lc.ite lc.T lc.T lc.var
    simp [open_E_rel, -irred, -and_imp]
    intro t'
    rw [please_save_me_QAQ (ite_reds_true h_lc) (t'' := t')]
    rintro ⟨h_steps, h_irred⟩
    cases h_steps with
    | refl => simp [open_V_rel]
    | trans h_cbv _ => cases h_cbv


/-! # Tests -/

example : safe .T := by
  unfold safe
  intro t' h_star
  cases h_star with
  | refl =>
    left
    apply value.T
  | trans h =>
    nomatch h

example : empty_multi_subst ∈ 𝒢⟦⬝⟧ := by
  simp
