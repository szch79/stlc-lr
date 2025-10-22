import Stlc.Stlc
import Stlc.Context
import Stlc.Typing
import Stlc.Semantics
import Stlc.OpenClosing
import Stlc.MultiSubst
import Stlc.Normalization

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
  { t |
          (⬝ ⊢ t : τ) ∧
        ∀ t',
          -- Closedness admissible from well-typedness
          (-- closed t ∧
          t ⟶* t' ∧ irred t') → t' ∈ τ.V_rel }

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
    { t | --lc t ∧ closed t ∧
          (⬝ ⊢ t : .arr τ₁ τ₂) ∧
          ∃ b, (t = .abs τ₁ b) ∧
            ∀ v, v ∈ τ₁.V_rel → (open₀ v b) ∈ τ₂.E_rel }

end

notation "𝒱⟦" τ "⟧" => V_rel τ
notation "ℰ⟦" τ "⟧" => E_rel τ


/--
Well-Behaved Multi-Substitutions

         γ ∈ 𝒢⟦∅⟧ ≜ γ = ∅ₛ
  γ ∈ 𝒢⟦Γ, x : τ⟧ ≜ ∃ γ' v. γ = γ'[x ↦ v] ∧ γ' ∈ 𝒢⟦Γ⟧ ∧ v ∈ 𝒱⟦τ⟧

with context well-formedness as presupposition.
-/
@[simp]
def Cx.G_rel : (Γ : Cx_wf) → Set (multi_subst Γ)
  | ⟨[], _⟩ => { ∅ₛ }
  | ⟨(x ∶ τ) :: Γ', ok_Γ⟩ =>
    { γ | let temp : ok Γ' ∧ x ∉ dom Γ' := by
            cases ok_Γ with
            | cons ok_Γ' x_notin_Γ' => exact ⟨ok_Γ', x_notin_Γ'⟩
          ∃ γ' v, γ = γ'[⟨x, temp.2⟩ ↦ v : τ]
            ∧ γ' ∈ G_rel ⟨Γ', temp.1⟩ ∧ v ∈ 𝒱⟦τ⟧ }

notation "𝒢⟦" Γ "⟧" => G_rel Γ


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
    obtain ⟨h_syn, t', h_eq_abs, h_vrel⟩ := h
    have h_lc_t := typing_regular h_syn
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

lemma value_irred : value t → irred t := by
  intro h_val
  cases h_val <;> {
    unfold irred
    intro ⟨t', h_step⟩
    nomatch h_step
  }

lemma irred_reds_refl : irred t → t ⟶* t' → t = t' := by
  intro h_irred h_mstep
  cases h_mstep with
  | refl => trivial
  | trans h_step h_mstep =>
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
  intro h_mstep₁
  constructor
  · intro ⟨h_mstep₂, h_irred⟩
    obtain ⟨res, ⟨h_res₁, h_res₂⟩⟩ := beta_confluence ⟨h_mstep₁, h_mstep₂⟩
    suffices h_q : t'' = res
    · subst h_q
      constructor <;> assumption
    · apply irred_reds_refl h_irred h_res₂
  · intro ⟨h_mstep₂, h_irred⟩
    constructor
    · apply reds_trans ⟨h_mstep₁, h_mstep₂⟩
    · assumption


/-! # Aux Lemmas -/

lemma pair_in_context_dom  : (x, τ) ∈ Γ → x ∈ dom Γ := by
  intro h_in_Γ
  induction Γ with
  | nil => nomatch h_in_Γ
  | cons pair Γ' ih =>
    cases h_in_Γ with
    | head => simp
    | tail _ h_in_Γ' =>
      simp
      right
      exact ih h_in_Γ'

lemma G_rel_subst_value :
  ∀ γ ∈ 𝒢⟦Γ⟧, (x ∶ τ) ∈ Γ.1 → γ̂(.fvar x) ∈ 𝒱⟦τ⟧ := by
  intro γ h_γ_grel h_mem
  obtain ⟨Γ_v, ok_Γ⟩ := Γ
  induction Γ_v with
  | nil => nomatch h_mem
  | cons pair Γ_v' ih =>
    cases h_mem with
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
        exact ih ok_Γ' γ' h_γ'_grel h_x_in_Γ_v'

      rw [h_extend]
      have h_x_neq_x' : x ≠ x' := by
        cases ok_Γ with
        | cons _ h_x'_notin_dom_Γ_v' =>
          intro h_x_eq_x'
          have := pair_in_context_dom h_x_in_Γ_v'
          rw [h_x_eq_x'] at this
          contradiction
      simp [h_x_neq_x']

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
  | abs h ih =>
    clear Γ t τ
    rename_i t τ₁ τ₂ Γ
    unfold fv
    obtain ⟨x, hx⟩ := pick_fresh_constr (dom Γ ∪ fv t)
    have hx_and := Finset.notMem_union.mp hx
    specialize ih x hx_and

    rw [dom] at ih
    rw [←close_open_var hx_and.2]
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
    nomatch x.2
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

-- lemma typing_lookup : (Γ ⊢ fvar x : τ) → ((x ∶ τ) ∈ Γ.1) := by
--   intro h_syn
--   cases h_syn
--   assumption

lemma multi_subst_subst {Γ : Cx_wf} :
  ∀ (γ : multi_subst Γ) (x : {x // x ∉ dom Γ}), closed u →
    γ[x ↦ u : τ]̂(t) = γ̂([u//x](t)) := by
  obtain ⟨Γ_v, ok_Γ⟩ := Γ
  intro γ ⟨x, hx⟩
  induction t with
  | T | F | bvar => simp
  | fvar y =>
    intro h_closed
    simp
    by_cases h : x = y
    · simp [h]
      exact (multi_subst_closed h_closed).symm
    · have h_neq : y ≠ x := fun h' => h h'.symm
      simp [h, h_neq]
  | abs _ _ ih =>
    intro h_closed
    simp
    exact ih h_closed
  | app _ _ ih₁ ih₂ =>
    intro h_closed
    simp
    exact ⟨ih₁ h_closed, ih₂ h_closed⟩
  | ite _ _ _ ih₁ ih₂ ih₃ =>
    intro h_closed
    simp
    exact ⟨ih₁ h_closed, ih₂ h_closed, ih₃ h_closed⟩

lemma V_rel_closed : t ∈ 𝒱⟦τ⟧ → closed t := by
  intro h
  induction τ with
  | bool =>
    rw [V_rel] at h
    rcases h with rfl | rfl <;> trivial
  | arr τ₁ τ₂ ih₁ ih₂ =>
    simp only [V_rel, Set.mem_setOf_eq] at h
    have := typing_closed h.1
    simpa

lemma subst_lemma {γ : multi_subst Γ} {x : {x // x ∉ dom Γ}} :
  γ ∈ 𝒢⟦Γ⟧ ∧ x # t ∧ v ∈ 𝒱⟦τ⟧ →
  open₀ v γ̂(t) = γ[x ↦ v : τ]̂(v_open₀ x t) := by
  intro ⟨h_γ_grel, h_fresh, h_v_vrel⟩
  obtain ⟨Γ_v, ok_Γ⟩ := Γ
  cases Γ_v with
  | nil =>
    simp_all [-v_open₀, -open₀, extend_empty_subst]
    apply subst_intro h_fresh
  | cons pair Γ_v' =>
    have h_v_closed := (V_rel_closed h_v_vrel)
    have h_lhs : open₀ v γ̂(t) = γ̂(open₀ v t) := by
      rw [G_rel_multi_subst_open h_γ_grel]
      -- This line states that all assignment terms in a well-behaved multi-
      -- substitution are closed terms.  We are proving it for the new mapping
      -- value `v` here.
      have : γ̂(v) = v := multi_subst_closed h_v_closed
      rw [this]
    rw [h_lhs]

    have := multi_subst_subst (t := (v_open₀ x t)) (τ := τ) (u := v)
                                   γ x h_v_closed
    rw [this]

    have h_open_vopen := subst_intro h_fresh (u := v)
    exact congr_arg (multi_subst_func γ) h_open_vopen

/-
In the Rocq artifact, this is named `fv_open`, but I don't like the name.
-/
-- lemma open_fv : fv (open₀ u t) ⊆ fv u ∪ fv t := by
--   intro x
--   unfold open₀
--   generalize 0 = k
--   induction t with
--   | _ => sorry

-- lemma open_term_closed : closed u ∧ closed t → closed (open₀ u t) := by
--   intro ⟨h_closed_u, h_closed_t⟩
--   have := open_fv (u := u) (t := t)
--   simp_all


/-! # Silly Lemmas Thanks to Small-Step Semantics -/

lemma ite_reds : lc (.ite t₁ t₂ t₃) ∧ t₁ ⟶* t₁' →
  (.ite t₁ t₂ t₃) ⟶* (.ite t₁' t₂ t₃) := by
  intro ⟨h_lc, h_t₁_t₁'⟩
  induction h_t₁_t₁' with
  | refl h =>
    apply star.refl h_lc
  | trans h₁ h₂ ih =>
    clear t₁ t₁'
    have h_lc_t' := (cbv_regular h₁).2
    cases h_lc
    rename_i _ h_lc_t₂ h_lc_t₃
    have h_trans := ih (lc.ite h_lc_t' h_lc_t₂ h_lc_t₃)
    have := by
      exact Cbv.ite h₁ h_lc_t₂ h_lc_t₃
    exact star.trans this h_trans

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

-- t --> t'    t' -->* t''
-- -----------------------  BETA-STAR-HEAD
--        t -->* t''

--     body t   value u
-- ------------------------  CBV-REDUCE
-- app (abs t) u -->_cbv tᵘ
-- body t → value u → Cbv (.app (.abs τ t) u) (open₀ u t)


lemma app_reds : lc (.app f a) →
  (f ⟶* lam) ∧ (lam = .abs τ b) →
  (a ⟶* a') →
  (.app f a) ⟶* open₀ a' b := by
  intro h_lc ⟨h_f_steps, h_f_eq_lam_b⟩ h_a_steps
  apply star.trans
  ·
    sorry
  · sorry
  · sorry

lemma real_app_reds : lc (.app (.abs τ b) a) →
  (.app (.abs τ b) a) ⟶* open₀ a b := by
  sorry

/-! # Cursed Lemmas -/

lemma V_rel_well_typed : t ∈ 𝒱⟦τ⟧ → ⬝ ⊢ t : τ := by
  intro h_t_vrel
  cases τ with
  | bool =>
    simp at h_t_vrel
    cases h_t_vrel <;> {
      subst_eqs
      (first | apply typing.T | apply typing.F)
    }
  | arr τ₁ τ₂ =>
    simp only [V_rel, Set.mem_setOf_eq] at h_t_vrel
    exact h_t_vrel.1

/--
This is a good evidence of "where is the preservation proof in semantic type
soundness"?

Here, we are proving that "substitution preserves typing" under the LR setup (
the G relation).
-/
lemma G_rel_subst_well_typed : (h_syn : (Γ ⊢ t : τ)) →
  ∀ γ ∈ 𝒢⟦Γ⟧, ⬝ ⊢ γ̂(t) : τ := by
  intro h_syn γ h_γ_grel
  have h_syn_copy := h_syn
  induction h_syn with
  | T | F =>
    rw [multi_subst_func]
    first | apply typing.T | apply typing.F
  | var h =>
    clear Γ t τ
    rename_i Γ x τ
    have := G_rel_subst_value γ h_γ_grel h
    exact V_rel_well_typed this
  | abs h ih =>
    clear Γ t τ
    rename_i b τ₁ τ₂ Γ
    rw [multi_subst_func]
    apply typing.abs
    intro x' hx'
    have ⟨x, hx⟩ := pick_fresh_constr (dom Γ ∪ fv b)
    have hx_and := Finset.notMem_union.mp hx

    have temp : (𝒱⟦τ₁⟧ : Set Tm).Nonempty := sorry
    obtain ⟨v, hv⟩ := temp
    have tt : ∃ v', v' ∈ 𝒱⟦τ₁⟧ := ⟨v, hv⟩
    have v : {v // v ∈ 𝒱⟦τ₁⟧} := ⟨Classical.choose tt, Classical.choose_spec tt⟩

    have h_closed_v : closed v := V_rel_closed v.2
    let γ' := γ[⟨x, hx_and.1⟩ ↦ v : τ₁]
    have : γ' ∈ 𝒢⟦⟨(x, τ₁) :: Γ.1, ok.cons Γ.2 hx_and.1⟩⟧ := by
      simp only [G_rel, Set.mem_setOf_eq]
      exists γ; exists v
      constructor
      · sorry
      · constructor
        · assumption
        · exact v.2
    have ih' := ih x hx_and γ' this (h x hx_and)
    -- By renaming lemma of typing
    have : x = x' := sorry
    subst this

    -- commutativity of multi-subst and var_opening
    have : γ̂(v_open₀ x b) = v_open₀ x γ̂(b) := sorry
    rw [←this]

    have := multi_subst_subst γ ⟨x, hx_and.1⟩ h_closed_v (t := (v_open₀ x b)) (τ := τ₁)
    rw [this] at ih'

    sorry
  | app h₁ h₂ ih₁ ih₂ =>
    rw [multi_subst_func]
    exact typing.app (ih₁ γ h_γ_grel h₁)
                     (ih₂ γ h_γ_grel h₂)
  | ite h₁ h₂ h₃ ih₁ ih₂ ih₃ =>
    rw [multi_subst_func]
    exact typing.ite (ih₁ γ h_γ_grel h₁)
                     (ih₂ γ h_γ_grel h₂)
                     (ih₃ γ h_γ_grel h₃)


/--
Lemma of Fundamental Property

A term `t` that is syntactically well-typed under the typing context `Γ` is also
semantically well-typed under `Γ`.  If Γ ⊢ t : τ, then Γ ⊨ t : τ.
-/
lemma fundamental_property : (Γ ⊢ t : τ) → (Γ ⊨ t : τ) := by
  intro h_syn
  unfold stsot
  intro γ h_γ_grel

  induction h_syn with
  | T | F =>
    first | rw [subst_T] | rw [subst_F]
    simp only [E_rel, Set.mem_setOf_eq]
    constructor
    first | exact typing.T | exact typing.F
    intro t' ⟨h_mstep, _⟩
    cases h_mstep with
    | refl => simp
    | trans => contradiction
  | ite h_syn₁ h_syn₂ h_syn₃ ih₁ ih₂ ih₃ =>
    clear Γ t τ
    rename_i Γ t₁ t₂ τ t₃

    specialize (ih₁ γ h_γ_grel)
    specialize (ih₂ γ h_γ_grel)
    specialize (ih₃ γ h_γ_grel)

    simp only [E_rel, Set.mem_setOf_eq] at ih₁ ih₂ ih₃ ⊢
    have h_syn_subst := typing.ite ih₁.1 ih₂.1 ih₃.1
    constructor
    exact h_syn_subst

    obtain ⟨t₁', h_mstep_t₁', h_val_t₁'⟩ := normalization ih₁.1
    have h_t₁'_T_or_F := ih₁.2 t₁' ⟨h_mstep_t₁', (value_irred h_val_t₁')⟩
    simp at h_t₁'_T_or_F

    intro t'
    have h_subst_lc := typing_regular h_syn_subst
    rcases h_t₁'_T_or_F with h_t₁'_T | h_t₁'_F
    · rw [h_t₁'_T] at h_mstep_t₁'
      simp only [multi_subst_func]
      suffices h_subst_steps : γ̂(t₁).ite γ̂(t₂) γ̂(t₃) ⟶* γ̂(t₂)
      · rw [please_save_me_QAQ h_subst_steps (t'' := t')]
        simp_all

      have h_mstep_g := ite_reds ⟨h_subst_lc, h_mstep_t₁'⟩
      have h_mstep_thn : T.ite γ̂(t₂) γ̂(t₃) ⟶* γ̂(t₂) :=
        ite_reds_true (lc.ite lc.T
                              (typing_regular ih₂.1)
                              (typing_regular ih₃.1))
      exact reds_trans ⟨h_mstep_g, h_mstep_thn⟩
    · rw [h_t₁'_F] at h_mstep_t₁'
      simp only [multi_subst_func]
      suffices h_subst_steps : γ̂(t₁).ite γ̂(t₂) γ̂(t₃) ⟶* γ̂(t₃)
      · rw [please_save_me_QAQ h_subst_steps (t'' := t')]
        simp_all

      have h_mstep_g := ite_reds ⟨h_subst_lc, h_mstep_t₁'⟩
      have h_mstep_thn : F.ite γ̂(t₂) γ̂(t₃) ⟶* γ̂(t₃) :=
        ite_reds_false (lc.ite lc.F
                               (typing_regular ih₂.1)
                               (typing_regular ih₃.1))
      exact reds_trans ⟨h_mstep_g, h_mstep_thn⟩
  | var h_x_in_Γ =>
    clear Γ t τ
    rename_i Γ x τ
    suffices h_q : γ̂(.fvar x) ∈ 𝒱⟦τ⟧
    · simp only [E_rel, Set.mem_setOf_eq]
      constructor
      exact V_rel_well_typed h_q
      intro t' ⟨h_mstep, _⟩
      have := irred_reds_refl (V_rel_irred h_q) h_mstep
      subst this
      exact h_q
    exact G_rel_subst_value γ h_γ_grel h_x_in_Γ
  | abs h ih =>
    clear Γ t τ
    rename_i b τ₁ τ₂ Γ

    simp only [E_rel, Set.mem_setOf_eq, multi_subst_func]
    have h_syn_subst : ⬝ ⊢ γ̂(Tm.abs τ₁ b) : τ₁.arr τ₂ := by
      have : Γ ⊢ Tm.abs τ₁ b : τ₁.arr τ₂ := by
        exact typing.abs h
      exact G_rel_subst_well_typed this γ h_γ_grel
    rw [multi_subst_func] at h_syn_subst
    constructor
    exact h_syn_subst

    intro t' ⟨h_mstep, h_irred⟩
    have : t' = (.abs τ₁ γ̂(b)) := by
      cases h_mstep <;> trivial
    subst this

    simp only [V_rel, Set.mem_setOf_eq]
    refine ⟨?_, ?_, ?_⟩
    · exact h_syn_subst
    · exact γ̂(b)
    · constructor
      · rfl
      · intro v h_v_vrel
        obtain ⟨x, hx⟩ := pick_fresh_constr (dom Γ ∪ fv b)
        obtain ⟨hx_notin_dom_Γ, hx_notin_fv_b⟩ := Finset.notMem_union.mp hx
        rw [subst_lemma (τ := τ₁) (x := ⟨x, hx_notin_dom_Γ⟩)
                        ⟨h_γ_grel, hx_notin_fv_b, h_v_vrel⟩]

        let γ' := γ[⟨x, hx_notin_dom_Γ⟩ ↦ v : τ₁]
        have : γ' ∈ 𝒢⟦⟨(x, τ₁) :: Γ.1, ok.cons Γ.2 hx_notin_dom_Γ⟩⟧ := by
          simp only [G_rel, Set.mem_setOf_eq]
          exists γ; exists v
        exact ih x ⟨hx_notin_dom_Γ, hx_notin_fv_b⟩ γ' this
  | app h_syn_f h_syn_a ih_f ih_a =>
    clear Γ t τ
    rename_i Γ f τ₁ τ₂ a

    specialize (ih_f γ h_γ_grel)
    specialize (ih_a γ h_γ_grel)

    simp only [E_rel, Set.mem_setOf_eq] at ih_f ih_a ⊢



    have h_syn_subst := typing.app ih_f.1 ih_a.1
    constructor
    exact h_syn_subst

    obtain ⟨f', h_mstep_f', h_val_f'⟩ := normalization ih_f.1
    obtain ⟨a', h_mstep_a', h_val_a'⟩ := normalization ih_a.1
    have h_f'_vrel := ih_f.2 f' ⟨h_mstep_f', (value_irred h_val_f')⟩
    have h_a'_vrel := ih_a.2 a' ⟨h_mstep_a', (value_irred h_val_a')⟩

    simp only [V_rel, Set.mem_setOf_eq] at h_f'_vrel
    obtain ⟨_, b, h_f'_eq_lam_b, h_b⟩ := h_f'_vrel
    have h_res_erel := h_b a' h_a'_vrel
    simp only [E_rel, Set.mem_setOf_eq] at h_res_erel
    obtain ⟨_, h_res⟩ := h_res_erel

    intro t'
    specialize h_res t'
    simp only [multi_subst_func]
    suffices h_mstep : .app γ̂(f) γ̂(a) ⟶* (open₀ a' b)
    · rw [please_save_me_QAQ h_mstep (t'' := t')]
      exact h_res
    have h_lc_subst_f := typing_regular ih_f.1
    have h_lc_subst_a := typing_regular ih_a.1
    exact app_reds (lc.app h_lc_subst_f h_lc_subst_a)
                   ⟨h_mstep_f', h_f'_eq_lam_b⟩
                   h_mstep_a'

/--
Lemma A (Corollary of Fundamental Property)

A term `t` that is syntactically well-typed under the empty typing context `∅`
is also semantically well-typed under `∅`.  If ∅ ⊢ t : τ, then ∅ ⊨ t : τ.
-/
lemma A : (⬝ ⊢ t : τ) → (⬝ ⊨ t : τ) := by
  exact fundamental_property (Γ := ⬝)

/--
Lemma B (Adequacy)

Semantically well-typed closed terms are safe.  If ⬝ ⊨ t : τ, then safe(t).
-/
lemma B : (⬝ ⊨ t : τ) → safe t := by
  intro h_sem
  simp [-irred] at h_sem
  obtain ⟨h_syn, h⟩ := h_sem
  intro t' h_mstep
  by_cases h_irred : irred t'
  · left
    have h_v : t' ∈ 𝒱⟦τ⟧ := h t' h_mstep h_irred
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
  exact B h_sem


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
    intro ⟨h_mstep, h_irred⟩
    cases h_mstep with
    | refl => simp [open_V_rel]
    | trans h_cbv _ => nomatch h_cbv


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
