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
  { t | closed t ∧
        ∀ t', (t ⟶* t' ∧ irred t') → t' ∈ τ.V_rel }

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

/-
Need this lemma to rewrite proof goals for "stepping".
-/
-- lemma please_save_me_QAQ : (t ⟶* t') →
--   (t ⟶* t'' ∧ irred t'' ↔ (t' ⟶* t'' ∧ irred t'')) := by
--   intro h_mstep₁
--   constructor
--   · rintro ⟨h_mstep₂, h_irred⟩
--     obtain ⟨res, ⟨h_res₁, h_res₂⟩⟩ := beta_confluence ⟨h_mstep₁, h_mstep₂⟩
--     suffices h_q : t'' = res
--     · subst h_q
--       constructor <;> assumption
--     · apply irred_reds_refl h_irred h_res₂
--   · intro ⟨h_mstep₂, h_irred⟩
--     constructor
--     · apply reds_trans ⟨h_mstep₁, h_mstep₂⟩
--     · assumption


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

lemma G_rel_multi_subst_value :
  ∀ γ ∈ 𝒢⟦Γ⟧, (x ∶ τ) ∈ Γ.val → γ̂(.fvar x) ∈ 𝒱⟦τ⟧ := by
  intro γ h_γ_grel h_x_in_Γ
  obtain ⟨Γ_v, ok_Γ⟩ := Γ
  induction Γ_v with
  | nil => nomatch h_x_in_Γ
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

/--
This lemma is not provable.

We can know this by reasoning about all possible moves:
1. Induction on `t`: but we have no information about what τ is, so we can't
   build the typing judgment.
2. Cases on τ: then we run into the circularity issue - the only hypothesis
   we have is the E relation, which can only be used by showing the existence
   of the terminating term of `t` and apply the E relation to it, with the
   help of the normalization theorem.  Then we are back to the starting point.
-/
lemma E_vel_well_typed : t ∈ ℰ⟦τ⟧ → ⬝ ⊢ t : τ := by
  intro h_t_erel
  simp [-irred, -closed, -and_imp] at h_t_erel
  sorry

/--
This lemma is not provable since `E_vel_well_typed` is not provable.
-/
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
    unfold V_rel at h_t_vrel
    rw [Set.mem_setOf_eq] at h_t_vrel
    obtain ⟨h_lc, h_closed, b, h_eq, h⟩ := h_t_vrel
    subst h_eq
    apply typing.abs
    rintro x h_x_notin_fv_b
    -- The only information about `b`'s well-typedness is from `h`,
    --   ∀ v ∈ 𝒱⟦τ₁⟧, v.open₀ b ∈ ℰ⟦τ₂⟧
    -- which is an E relation.  Therefore we also need to prove that
    -- E relation indicates well-typedness as well, essentially.
    sorry

/--
This lemma is not provable since `V_vel_well_typed` is not provable.
-/
lemma G_rel_subst_well_typed : (h_ty : (Γ ⊢ t : τ)) →
  ∀ γ ∈ 𝒢⟦Γ⟧, ⬝ ⊢ γ̂(t) : τ := by
  intro h_ty γ h_γ_grel
  induction h_ty with
  | T | F =>
    rw [multi_subst_func]
    first | apply typing.T | apply typing.F
  | var h_pair_in_Γ =>
    clear Γ t τ
    rename_i Γ x τ
    -- Here we used an unprovable lemma.
    have h_subst_t_vrel := G_rel_multi_subst_value γ h_γ_grel h_pair_in_Γ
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
  | abs h ih =>
    clear Γ t τ
    rename_i t τ₁ τ₂ Γ
    unfold fv
    obtain ⟨x, hx⟩ := pick_fresh_constr (dom Γ ∪ fv t)
    obtain hx_and := Finset.notMem_union.mp hx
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

lemma multi_subst_subst {Γ : Cx_wf} :
  ∀ (γ : multi_subst Γ) (x : {x // x ∉ dom Γ}), closed u →
    γ[x ↦ u : τ]̂(t) = γ̂([u//x](t)) := by
  obtain ⟨Γ_v, ok_Γ⟩ := Γ
  rintro γ ⟨x, hx⟩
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
    unfold V_rel at h
    obtain ⟨_, h_closed, _, _⟩ := h
    exact h_closed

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
    have h_closed_v := V_rel_closed h_v_vrel
    have h_lhs : open₀ v γ̂(t) = γ̂(open₀ v t) := by
      rw [G_rel_multi_subst_open h_γ_grel]
      -- This line states that all assignment terms in a well-behaved multi-
      -- substitution are closed terms.  We are proving it for the new mapping
      -- value `v` here.
      have : γ̂(v) = v := multi_subst_closed h_closed_v
      rw [this]
    rw [h_lhs]

    have h_rhs := multi_subst_subst (t := (v_open₀ x t)) (τ := τ) (u := v)
                                    γ x h_closed_v
    rw [h_rhs]

    have := subst_intro h_fresh (u := v)
    exact congr_arg (multi_subst_func γ) this

/--
In the Rocq artifact, this is named `fv_open`, but I don't like the name.
-/
lemma open_fv : fv (open₀ u t) ⊆ fv u ∪ fv t := by
  intro x
  unfold open₀
  generalize 0 = k
  induction t with
  | _ => sorry

lemma open_term_closed : closed u ∧ closed t → closed (open₀ u t) := by
  rintro ⟨h_closed_u, h_closed_t⟩
  have := open_fv (u := u) (t := t)
  simp_all

lemma var_open_rec_lc : lc u → ∀ k, var_opening k x u = u := by sorry

/--
From Nada Amin's Dafny code.
-/
def make_V0 : (τ : Ty) → ∃ t, t ∈ 𝒱⟦τ⟧
  | .bool => by
    exists .T
    simp
  | .arr τ₁ τ₂ => by
    have ⟨b, hb⟩ := make_V0 τ₁
    have h_lc_b := value_regular (V_rel_value hb)
    exists (.abs τ₁ b)
    simp
    constructor
    · apply lc.abs
      · intro x hx
        simp
        have := var_open_rec_lc (x := x) h_lc_b 0
        rw [this]
        assumption
      · exists ∅
    · sorry

lemma open_fv_rev : closed u ∧ closed (open₀ u t) → closed t := by
  sorry

lemma G_rel_multi_subst_fv : (Γ ⊢ t : τ) →
  ∀ γ ∈ 𝒢⟦Γ⟧, closed γ̂(t) := by
  intro h_syn γ h_γ_grel
  have h_fv := typing_closed h_syn

  induction h_syn with
  | T | F => simp
  | var h =>
    simp_all [-multi_subst_func]
    have := G_rel_multi_subst_value γ h_γ_grel h
    exact V_rel_closed this
  | abs h ih =>
    clear Γ t τ
    rename_i t τ₁ τ₂ Γ
    simp
    obtain ⟨x, hx⟩ := pick_fresh_constr (dom Γ ∪ fv t)
    obtain hx_and := Finset.notMem_union.mp hx

    -- This is what I dislike about the proof, feels disconnected from the rest
    -- of the proof.
    have ⟨v, h_v_vrel⟩ := make_V0 τ₁

    have h_closed_v : closed v := V_rel_closed h_v_vrel
    let γ' := γ[⟨x, hx_and.1⟩ ↦ v : τ₁]
    have : γ' ∈ 𝒢⟦⟨(x, τ₁) :: Γ.1, ok.cons Γ.2 hx_and.1⟩⟧ := by
      simp only [G_rel, Set.mem_setOf_eq]
      exists γ; exists v
    have ih' := ih x hx_and γ' this (typing_closed (h x hx_and))

    have := subst_lemma (τ := τ₁) (x := ⟨x, hx_and.1⟩)
                        ⟨h_γ_grel, hx_and.2, h_v_vrel⟩
    rw [←this] at ih'
    apply open_fv_rev ⟨h_closed_v, ih'⟩
  | app h₁ h₂ ih₁ ih₂ =>
    simp
    exact ⟨ih₁ γ h_γ_grel (typing_closed h₁),
           ih₂ γ h_γ_grel (typing_closed h₂)⟩
  | ite h₁ h₂ h₃ ih₁ ih₂ ih₃ =>
    simp
    exact ⟨ih₁ γ h_γ_grel (typing_closed h₁),
           ih₂ γ h_γ_grel (typing_closed h₂),
           ih₃ γ h_γ_grel (typing_closed h₃)⟩

/-! # Silly Lemmas Thanks to Small-Step Semantics -/

lemma ite_reds : lc (.ite t₁ t₂ t₃) ∧ t₁ ⟶* t₁' →
  (.ite t₁ t₂ t₃) ⟶* (.ite t₁' t₂ t₃) := by
  rintro ⟨h_lc, h_t₁_t₁'⟩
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
  rintro h_lc ⟨h_f_steps, h_f_eq_lam_b⟩ h_a_steps
  apply star.trans
  ·
    sorry
  · sorry
  · sorry

lemma real_app_reds : lc (.app (.abs τ b) a) →
  (.app (.abs τ b) a) ⟶* open₀ a b := by
  sorry

lemma cbv_to_cbv_star : (t ⟶ t') → t ⟶* t' := by
  intro h_step
  apply star.trans
  · assumption
  · apply star.refl (cbv_regular h_step).2


/-! # WIP -/

lemma ite_must_take_branch :
  (t ⟶* t') →
  (t = .ite t₁ t₂ t₃) →
  irred t' →
  ¬ (∃ t₁', t' = .ite t₁' t₂ t₃) →
  (t₁ ⟶* T) ∨ (t₁ ⟶* F) := by
  intro h_mstep
  -- Stronger IH that works on any t that is an ITE.
  revert t₁ t₂ t₃

  induction h_mstep with
  | refl h_lc_t =>
    intro t₁ _ _ h_t_eq_ite _ h_t'_not_ite
    exfalso
    apply h_t'_not_ite ⟨t₁, h_t_eq_ite⟩
  | trans h_step h_trans ih =>
    intro _ _ _ h_t_eq_ite h_irred_res h_res_not_ite
    subst h_t_eq_ite
    cases h_step with
    | ite h_step_t₁' =>
      have := ih rfl h_irred_res h_res_not_ite
      cases this with
      | inl h => left; exact star.trans h_step_t₁' h
      | inr h => right; exact star.trans h_step_t₁' h
    | ite_true =>
      left
      exact star.refl lc.T
    | ite_false =>
      right
      exact star.refl lc.F

lemma irred_ite_irred_guard : irred (.ite t₁ t₂ t₃) → irred t₁ := sorry

lemma ite_steps_guard_steps : (.ite t₁ t₂ t₃  ⟶* .ite t₁' t₂ t₃) →
  (t₁ ⟶* t₁') := sorry
    -- cases h_mstep
    -- · constructor
    --   · apply star.refl h_lc_t₁
    --   · simp only [h_eq_t₁'] at h_irred
    --     apply irred_ite_irred_guard h_irred
    -- · rename_i _ h_step _
    --   constructor
    --   ·
    --     sorry
    --   · sorry
      -- cases h_step
      -- · constructor
      --   · apply ite_steps_guard_steps
      --     apply cbv_to_cbv_star
      --     simp_all
      --     sorry
      --   · sorry

lemma ite_steps_irred_guard_steps_irred : .ite t₁ t₂ t₃ ⟶* t' ∧ irred t' →
  ∃ t₁', t₁ ⟶* t₁' ∧ irred t₁' := by
  intro ⟨h_mstep, h_irred⟩

  -- Does ite t₁ t₂ t₃ get stuck at an ite form?
  by_cases h : ∃ t₁', t' = .ite t₁' t₂ t₃
  · obtain ⟨t₁', h_eq_t₁'⟩ := h
    exists t₁'
    rw [h_eq_t₁'] at h_mstep
    constructor
    · apply ite_steps_guard_steps h_mstep
    · rw [h_eq_t₁'] at h_irred
      apply irred_ite_irred_guard h_irred
  · have := ite_must_take_branch h_mstep rfl h_irred h
    cases this
    · exists T
      constructor
      · assumption
      · apply value_irred (value.T)
    · exists F
      constructor
      · assumption
      · apply value_irred (value.F)

/--
This lemma allows us to extract the midway of a reduction t ⟶* t' ∧ irred t',
which is the later half (t'' ⟶* t') in t ⟶* t'' ⟶* t'.
-/
lemma reds_midway : (t ⟶* t') ∧ irred t' →
  t ⟶* t'' → t'' ⟶* t' := by
  intro ⟨h_mstep_t', h_irred_t'⟩ h_mstep_t''
  have ⟨res, ⟨h_t'_steps_res, h_t''_steps_res⟩⟩ := beta_confluence ⟨h_mstep_t', h_mstep_t''⟩
  suffices h_q : t' = res
  · subst h_q
    assumption
  exact irred_reds_refl h_irred_t' h_t'_steps_res

lemma context_extend_dom {Γ : Cx_wf} : ∀ x : ℕ,
  x ∉ dom Γ →
  dom ((x ∶ τ) :: Γ.1) = dom Γ ∪ {x} := by
  sorry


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
    simp only [E_rel, Set.mem_setOf_eq]
    constructor
    · simp
    · intro _ ⟨h_mstep, _⟩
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
    constructor
    · simp
      exact ⟨ih₁.1, ih₂.1, ih₃.1⟩
    · intro t' h_mstep_irred_t'
      obtain ⟨t₁', h_mstep_irred_t₁'⟩ := ite_steps_irred_guard_steps_irred h_mstep_irred_t'
      have h_t₁'_vrel := ih₁.2 t₁' h_mstep_irred_t₁'

      have h_lc := (cbv_star_regular h_mstep_irred_t'.1).1
      cases h_lc
      rename_i h_lc_t₁ h_lc_t₂ h_lc_t₃
      rw [multi_subst_func] at h_mstep_irred_t'
      simp at h_t₁'_vrel
      rcases h_t₁'_vrel with h_t₁'_T | h_t₁'_F
      · rw [h_t₁'_T] at h_mstep_irred_t₁'
        have h_mstep_g := ite_reds ⟨lc.ite h_lc_t₁ h_lc_t₂ h_lc_t₃, h_mstep_irred_t₁'.1⟩
        have h_mstep_thn := ite_reds_true (lc.ite lc.T h_lc_t₂ h_lc_t₃)
        have := reds_trans ⟨h_mstep_g, h_mstep_thn⟩
        have := reds_midway h_mstep_irred_t' this
        exact ih₂.2 t' ⟨this, h_mstep_irred_t'.2⟩
      · rw [h_t₁'_F] at h_mstep_irred_t₁'
        have h_mstep_g := ite_reds ⟨lc.ite h_lc_t₁ h_lc_t₂ h_lc_t₃, h_mstep_irred_t₁'.1⟩
        have h_mstep_thn := ite_reds_false (lc.ite lc.F h_lc_t₂ h_lc_t₃)
        have := reds_trans ⟨h_mstep_g, h_mstep_thn⟩
        have := reds_midway h_mstep_irred_t' this
        exact ih₃.2 t' ⟨this, h_mstep_irred_t'.2⟩
  | var h_x_in_Γ =>
    clear Γ t τ
    rename_i Γ x τ
    suffices h_q : γ̂(.fvar x) ∈ 𝒱⟦τ⟧
    · simp only [E_rel, Set.mem_setOf_eq]
      constructor
      · exact V_rel_closed h_q
      · intro t' ⟨h_mstep, _⟩
        have := irred_reds_refl (V_rel_irred h_q) h_mstep
        subst this
        exact h_q
    exact G_rel_multi_subst_value γ h_γ_grel h_x_in_Γ
  | abs h ih =>
    clear Γ t τ
    rename_i b τ₁ τ₂ Γ

    obtain ⟨x, hx⟩ := pick_fresh_constr (dom Γ ∪ fv b)
    obtain ⟨hx_notin_dom_Γ, hx_notin_fv_b⟩  := Finset.notMem_union.mp hx

    have h_closed : (Tm.abs τ₁ γ̂(b)).closed := by
      have := h x ⟨hx_notin_dom_Γ, hx_notin_fv_b⟩
      have temp := typing_closed this
      have := context_extend_dom (Γ := Γ) (τ := τ₁) x hx_notin_dom_Γ
      rw [this] at temp
      have := open_var_fv (x := x) (t := b)
      sorry

    simp only [E_rel, Set.mem_setOf_eq, multi_subst_func]
    constructor
    · exact h_closed
    · intro t' ⟨h_mstep, _⟩

      have h_t'_eq_abs : t' = (.abs τ₁ γ̂(b)) := by
        cases h_mstep <;> trivial
      subst h_t'_eq_abs

      simp only [V_rel, Set.mem_setOf_eq]
      refine ⟨?_, ?_, ?_⟩
      · exact (cbv_star_regular h_mstep).1
      · exact h_closed
      · exists γ̂(b)
        simp only [true_and]

        intro v h_v_vrel
        rw [subst_lemma (τ := τ₁) (x := ⟨x, hx_notin_dom_Γ⟩)
                        ⟨h_γ_grel, hx_notin_fv_b, h_v_vrel⟩]

        let γ' := γ[⟨x, hx_notin_dom_Γ⟩ ↦ v : τ₁]
        have h_q : γ' ∈ 𝒢⟦⟨(x, τ₁) :: Γ.1, ok.cons Γ.2 hx_notin_dom_Γ⟩⟧ := by
          simp only [G_rel, Set.mem_setOf_eq]
          exists γ; exists v
        exact ih x ⟨hx_notin_dom_Γ, hx_notin_fv_b⟩ γ' h_q
  | app h_syn_f h_syn_a ih_f ih_a =>
    clear Γ t τ
    rename_i Γ f τ₁ τ₂ a

    specialize (ih_f γ h_γ_grel)
    specialize (ih_a γ h_γ_grel)

    have h_syn_f' : ⬝ ⊢ γ̂(f) : .arr τ₁ τ₂ := G_rel_subst_well_typed h_syn_f γ h_γ_grel
    obtain ⟨f', h_val_f'⟩ := normalization h_syn_f'
    have h_syn_a' : ⬝ ⊢ γ̂(a) : τ₁ := G_rel_subst_well_typed h_syn_a γ h_γ_grel
    obtain ⟨a', h_val_a'⟩ := normalization h_syn_a'

    have h_closed_f : closed γ̂(f) := by
      have := typing_closed h_syn_f'
      simpa
    simp only [E_rel, and_imp, Set.mem_setOf_eq] at ih_f
    have h_f'_vrel := ih_f f' h_closed_f h_val_f'.1 (value_irred h_val_f'.2)

    have h_closed_a : closed γ̂(a) := by
      have := typing_closed h_syn_a'
      simpa
    simp only [E_rel, and_imp, Set.mem_setOf_eq] at ih_a
    have h_a'_vrel := ih_a a' h_closed_a h_val_a'.1 (value_irred h_val_a'.2)

    simp only [V_rel, Set.mem_setOf_eq] at h_f'_vrel
    obtain ⟨h_lc_f', h_f'_closed, b, h_f'_eq_lam_b, h_b⟩ := h_f'_vrel
    have h_res := h_b a' h_a'_vrel
    simp only [E_rel, Set.mem_setOf_eq] at h_res

    simp [-irred, -V_rel, -and_imp, -closed]
    intro t'
    rw [and_imp]
    intro
    specialize h_res t'
    suffices h_mstep : .app γ̂(f) γ̂(a) ⟶* (open₀ a' b)
    · rw [please_save_me_QAQ h_mstep (t'' := t')]
      simp only [and_imp] at h_res ⊢
      have : (a'.open₀ b).closed := by
        have h_a'_closed : closed a' := V_rel_closed h_a'_vrel
        have h_b_closed : closed b := by
          rw [h_f'_eq_lam_b] at h_f'_closed
          simpa
        exact open_term_closed ⟨h_a'_closed, h_b_closed⟩
      exact h_res this

    have h_f_lc := typing_regular h_syn_f
    have h_a_lc := typing_regular h_syn_a
    have := multi_subst_lc γ (lc.app h_f_lc h_a_lc)
    exact app_reds this
                   ⟨h_val_f'.1, h_f'_eq_lam_b⟩
                   h_val_a'.1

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
  unfold safe
  intro t' h_mstep
  by_cases h_irred : irred t'
  · left
    have h_v : t' ∈ 𝒱⟦τ⟧ := h_sem.2 t' h_mstep h_irred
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
each multi-substitution is a closing substitution; also, since we are using
locally nameless representation (and therefore we have `open₀`), we need
to guard the `v` in `(open₀ v t')` with closedness property as well to make
sure that this singleton opening (substitution) is closing.
2. Allow any terms in a multi-substitution, but then at the G relation, we
saying that those who have open assignment terms are not well-behaved.

We opt for the second solution for the following consideration:

Solution 1 under locally nameless representation isn't as clean as that under
the paper proof, since we need to guard both multi-substitutions and `open₀`.

The singleton substitution does not require term closedness either, and this
is indeed the textbook definition of "substitution functions".  The closedness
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
    intro t' ⟨h_mstep, h_irred⟩
    have h_T_irred := value_irred .T
    have h_t'_steps_T := reds_midway ⟨ite_reds_true h_lc, h_T_irred⟩
                                     h_mstep
    have := irred_reds_refl h_irred h_t'_steps_T
    subst this
    simp [open_V_rel]

/--
An example that the E relation (without closedness guard) accepts open terms.
-/
example : ⟪if true then true else #0⟫ ∈ open_E_rel (.bool) := by
  simp only [open_E_rel, Set.mem_setOf_eq]
  intro t' ⟨h_mstep, h_irred⟩
  have h_lc := (cbv_star_regular h_mstep).1
  have h_T_irred := value_irred .T
  have h_t'_steps_T := reds_midway ⟨ite_reds_true h_lc, h_T_irred⟩
                                   h_mstep
  have := irred_reds_refl h_irred h_t'_steps_T
  subst this
  simp [open_V_rel]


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


/-!
# My Failures

Why are closedness and well-typedness under empty context of substituted terms
both difficult to deal with?  If not unprovable, why do we not have them
anyways?

Claim: the way we setup the G relation restricts us from reasoning about
substituted terms for these questions.

         γ ∈ 𝒢⟦∅⟧ ≜ γ = ∅ₛ
  γ ∈ 𝒢⟦Γ, x : τ⟧ ≜ ∃ γ' v. γ = γ'[x ↦ v] ∧ γ' ∈ 𝒢⟦Γ⟧ ∧ v ∈ 𝒱⟦τ⟧

We hereby need to answer these questions:
1. What's the common point of these questions?
2. Why are such questions unprovable without AoC?
3. Why not just prove with AoC?

Answers:
1. The common point of the two problems is that they are both in the form of

  Γ ⊢ t : τ → ∀ γ ∈ 𝒢⟦τ⟧, P(γ̂(t))

where P is the property we want to conclude (closedness and well-typedness
under empty context).  In fact, this is exactly the form of the fundamental
property lemma, where P is the property of "in the E relation":

  Γ ⊢ t : τ → Γ ⊨ t : τ
  Γ ⊢ t : τ → ∀ γ ∈ 𝒢⟦τ⟧. γ̂(t) ∈ ℰ⟦τ⟧

Such form of proof obligation suggests that when we want to add additional
information into the logical relation, we are compelled to prove the
"fundamental property" lemma for the new information, due to the "lifting"
nature of LR proofs.


2. Now we do a case analysis on all the possible steps we can take:
- Induction on the term `t`
  This is subsumed by induction on the typing derivation, which provides
  both the structural information about terms and entra premises in typing
  rules.

  To be specific, all proofs of such questions will get stuck when reasoning
  about the extended context (i.e., the `fvar` case), due to the lack of the
  freshness information about the new variable.

- Case analysis on `τ`
  No inductive hypotheses, and therefore can't reason about the subterms with
  termination gauranteed.

- Induction on the typing derivation `Γ ⊢ t : τ`
  At the `abs` case, we will get the hypothesis from the abs typing rule and
  the IH in the form of:

  h : ∀ x ∉ (dom Γ ∪ fv t). Γ, x : τ₁ ⊢ body : τ₂
  ih : ∀ x ∉ (dom Γ ∪ fv t). ∀ γ ∈ 𝒢⟦Γ, x : τ₁⟧. Γ, x : τ₁ ⊢ body : τ₂ → P(γ̂(body))

  which seems provable by getting the typing judgment for body from h, and
  send it to ih.  However, we are not able to construct a witness for a well-
  behaved substitution for the extended context, therefore forever preventing
  us from applying the IH.  Meaning that, unless we introduce AoC to get a
  random `v ∈ 𝒱⟦τ₁⟧`, we won't be able to proceed.

3. Amal's definition of LR is like a toss-and-catch: the abs case of the V
relation says that for a given v ∈ 𝒱⟦τ₁⟧, we have the following property for
the body.  And exactly in the G relation, we defined that such v by defining
the substitution for extended context.  The v, provided as a premise in the
V relation, is catched by the G relation for γ' = γ[x ↦ v].  However, other
seemingly admissible properties we add to the LR do not enjoy such elegance.
They are like ugly tumors attached to the well-designed system, without a
designated pitcher, and therefore falls out of the beautiful plumber work.

To be more specific, LRs are dual - one always designs a pitcher and a catcher
at the same time.  A non-LR property (like well-typedness, closedness, etc.)
falls out of the design space, and therefore causes trouble in an LR proof.
-/
