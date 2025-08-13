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
  { t | ∀ t', (t ⟶* t' ∧ irred t') → t' ∈ τ.V_rel }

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
    { t | lc t ∧
          ∃ t', (t = .abs τ₁ t') ∧
            ∀ v, v ∈ τ₁.V_rel ∧ closed v → (open₀ v t') ∈ τ₂.E_rel }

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
            ∧ γ' ∈ G_rel ⟨Γ', temp.1⟩ ∧ v ∈ 𝒱⟦τ⟧ ∧ closed v }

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
    obtain ⟨h_lc_t, t', h_eq_abs, h_vrel⟩ := h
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

lemma cbv_cbv_star : (t ⟶ t') → (t ⟶* t') := by
  intro h_step
  apply star.trans
  · exact h_step
  · exact star.refl (cbv_regular h_step).2

lemma reds_trans : t ⟶* t' ∧ t' ⟶* t'' → t ⟶* t'' := by
  intro ⟨h_mstep₁, h_mstep₂⟩
  induction h_mstep₁ with
  | refl => assumption
  | trans h_step₁ h_trans₁ ih =>
    have := ih h_mstep₂
    exact star.trans h_step₁ this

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
  have ⟨Γ_v, ok_Γ⟩ := Γ
  induction Γ_v with
  | nil => nomatch h_x_in_Γ
  | cons pair Γ_v' ih =>
    cases h_x_in_Γ with
    | head =>
      rw [G_rel, Set.mem_setOf_eq] at h_γ_grel
      have ⟨γ', v, h⟩ := h_γ_grel
      simp_all
    | tail _ h_x_in_Γ_v' =>
      have ⟨x', τ'⟩ := pair
      rw [G_rel, Set.mem_setOf_eq] at h_γ_grel
      have ⟨γ', _, h_extend, h_γ'_grel, h_v_vrel, _⟩ := h_γ_grel

      suffices h_q : γ̂(fvar x) = γ'̂(fvar x)
      · have : ok Γ_v' := by
          cases ok_Γ with
          | cons h _ => exact h
        have := ih this γ' h_γ'_grel h_x_in_Γ_v'
        simpa only [h_q]

      rw [h_extend]
      have h_x_neq_x' : x ≠ x' := by
        cases ok_Γ with
        | cons _ h_x'_notin_dom_Γ_v' =>
          intro h_x_eq_x'
          have := pair_in_context_dom h_x_in_Γ_v'
          rw [h_x_eq_x'] at this
          contradiction
      simp [h_x_neq_x']

lemma G_rel_multi_subst_closed :
  ∀ γ ∈ 𝒢⟦Γ⟧, (x ∶ τ) ∈ Γ.val → closed γ̂(.fvar x) := by
  intro γ h_γ_grel h_x_in_Γ
  have ⟨Γ_v, ok_Γ⟩ := Γ
  induction Γ_v with
  | nil => nomatch h_x_in_Γ
  | cons pair Γ_v' ih =>
    cases h_x_in_Γ with
    | head =>
      rw [G_rel, Set.mem_setOf_eq] at h_γ_grel
      have ⟨γ', v, h⟩ := h_γ_grel
      simp_all
    | tail _ h_x_in_Γ_v' =>
      have ⟨x', τ'⟩ := pair
      rw [G_rel, Set.mem_setOf_eq] at h_γ_grel
      have ⟨γ', _, h_extend, h_γ'_grel, h_v_vrel, _⟩ := h_γ_grel

      suffices h_q : γ̂(fvar x) = γ'̂(fvar x)
      · have : ok Γ_v' := by
          cases ok_Γ with
          | cons h _ => exact h
        have := ih this γ' h_γ'_grel h_x_in_Γ_v'
        simpa only [h_q]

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
    obtain ⟨γ', v, h_extend, h_γ'_grel, h_v_vrel, _⟩ := h_γ_grel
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
  induction t generalizing k with
  | T | F | app | ite | abs => simp_all
  | bvar i =>
    simp; intros; split_ifs <;> simp
  | fvar y =>
    simp only [multi_subst_func, opening]
    split
    · intro h_γ_grel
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

lemma subst_lemma {γ : multi_subst Γ} {x : {x // x ∉ dom Γ}} :
  γ ∈ 𝒢⟦Γ⟧ ∧ x # t ∧ v ∈ 𝒱⟦τ⟧ ∧ closed v →
  open₀ v γ̂(t) = γ[x ↦ v : τ]̂(v_open₀ x t) := by
  intro ⟨h_γ_grel, h_fresh, h_v_vrel, h_closed_v⟩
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
lemma open_fv : ∀ u t, fv (open₀ u t) ⊆ fv u ∪ fv t := by
  intro u t
  unfold open₀
  generalize 0 = k
  induction t generalizing k with
  | T | F | fvar => simp
  | bvar i =>
    intro
    simp
    split_ifs <;> simp
  | abs _ b ih =>
    simp
    exact ih (k + 1)
  | app _ _ ih₁ ih₂ =>
    simp
    apply Finset.union_subset
    · apply trans (ih₁ k)
      apply Finset.union_subset_union_right
      exact Finset.subset_union_left
    · apply trans (ih₂ k)
      apply Finset.union_subset_union_right
      exact Finset.subset_union_right
  | ite _ _ _ ih₁ ih₂ ih₃ =>
    simp
    intro x hx

    cases Finset.mem_union.mp hx with
    | inl h₁ =>
      have := ih₁ k h₁
      cases Finset.mem_union.mp this with
      | inl hu =>
        exact Finset.mem_union_left _ hu
      | inr ht₁ =>
        apply Finset.mem_union_right
        exact Finset.mem_union_left _ ht₁
    | inr h₂₃ =>
      cases Finset.mem_union.mp h₂₃ with
      | inl h₂ =>
        have := ih₂ k h₂
        cases Finset.mem_union.mp this with
        | inl hu =>
          exact Finset.mem_union_left _ hu
        | inr ht₂ =>
          apply Finset.mem_union_right
          apply Finset.mem_union_right
          exact Finset.mem_union_left _ ht₂
      | inr h₃ =>
        have := ih₃ k h₃
        cases Finset.mem_union.mp this with
        | inl hu =>
          exact Finset.mem_union_left _ hu
        | inr ht₃ =>
          apply Finset.mem_union_right
          apply Finset.mem_union_right
          exact Finset.mem_union_right _ ht₃

-- lemma open_term_closed : closed u ∧ closed t → closed (open₀ u t) := by
--   rintro ⟨h_closed_u, h_closed_t⟩
--   have := open_fv (u := u) (t := t)
--   simp_all

/-! # Silly Lemmas Thanks to Small-Step Semantics -/

lemma ite_reds : lc (.ite t₁ t₂ t₃) ∧ (t₁ ⟶* t₁') →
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

lemma app_reds_func : lc (.app f a) ∧ (f ⟶* f') →
  (.app f a) ⟶* (.app f' a) := by
  intro ⟨h_lc, h_mstep_f'⟩
  cases h_lc
  rename_i h_lc_f h_lc_a
  induction h_mstep_f' with
  | refl =>
    apply star.refl (lc.app h_lc_f h_lc_a)
  | trans h_step h_trans ih =>
    apply star.trans (Cbv.app_1 h_step h_lc_a)
                     (ih (cbv_regular h_step).2)

lemma app_reds_arg : lc (.app f a) ∧ (a ⟶* a') ∧ value f →
  (.app f a) ⟶* .app f a' := by
  intro ⟨h_lc, h_mstep_a', h_value_f⟩
  cases h_lc
  rename_i h_lc_f h_lc_a
  induction h_mstep_a' with
  | refl =>
    apply star.refl (lc.app h_lc_f h_lc_a)
  | trans h_step h_trans ih =>
    apply star.trans (Cbv.app_2 h_value_f h_step)
                     (ih (cbv_regular h_step).2)


lemma app_reds : lc (.app f a) →
  (f ⟶* f') ∧ value f' ∧ f' = (.abs τ b) →
  (a ⟶* a') ∧ value a' →
  (.app f a) ⟶* open₀ a' b := by
  intro h_lc ⟨h_mstep_f', h_val_f', h_f'_eq_lam_b⟩ ⟨h_mstep_a', h_val_a'⟩
  have h_mstep_func := app_reds_func ⟨h_lc, h_mstep_f'⟩
  have h_mstep_arg := app_reds_arg ⟨(cbv_star_regular h_mstep_func).2,
                                    h_mstep_a',
                                    h_val_f'⟩
  have temp := reds_trans ⟨h_mstep_func, h_mstep_arg⟩
  have : .app f' a' ⟶ open₀ a' b := by
    subst h_f'_eq_lam_b
    apply Cbv.reduce
    · exact lc_abs_iff_body.mp (value_regular h_val_f')
    · exact h_val_a'
  have := cbv_cbv_star this
  exact reds_trans ⟨temp, this⟩

lemma cbv_to_cbv_star : (t ⟶ t') → t ⟶* t' := by
  intro h_step
  apply star.trans
  · assumption
  · apply star.refl (cbv_regular h_step).2


/-! # WIP -/

/--
Basically the same as `open_rec_lc_ind`.
-/
lemma var_open_rec_lc_ind : i ≠ j →
  var_opening i x (var_opening j y t) = var_opening j y t →
  var_opening i x t = t := by
  induction t generalizing i j with
  | T | F | fvar => simp
  | bvar _ =>
    intro _ h_eq
    simp only [var_opening, ite_eq_right_iff] at h_eq ⊢
    split_ifs at h_eq <;> try intros; simp_all
  | abs _ b ih =>
    simp
    intro  h_nq h_eq
    exact (ih (Iff.mpr Nat.succ_ne_succ h_nq) h_eq)
  | app _ _ ih₁ ih₂ =>
    intro h_nq h_eq
    simp_all
    exact ⟨ih₁ h_nq h_eq.1, ih₂ h_nq h_eq.2⟩
  | ite _ _ _ ih₁ ih₂ ih₃ =>
    intro h_nq h_eq
    simp_all
    exact ⟨ih₁ h_nq h_eq.1, ih₂ h_nq h_eq.2.1, ih₃ h_nq h_eq.2.2⟩

/--
Basically the same as `open_rec_lc`.
-/
lemma var_open_rec_lc : lc u → ∀ k, var_opening k x u = u := by
  intro h_lc
  induction h_lc with
  | T | F | var | app | ite => simp_all
  | abs _ _ ih =>
    intro k
    rename_i b _ L _
    simp [var_opening]
    have ⟨x, hx⟩ := pick_fresh L
    apply var_open_rec_lc_ind (j := 0) (y := x)
    · apply Nat.succ_ne_zero
    · exact ih x hx (k + 1)

/--
Inspired by Nada Amin's Dafny code.
-/
def make_V0 : (τ : Ty) → ∃ t, t ∈ 𝒱⟦τ⟧ ∧ closed t
  | .bool => by
    exists .T
    simp
  | .arr τ₁ τ₂ => by
    have ⟨b, h_b_vrel, h_closed_b⟩ := make_V0 τ₂
    have h_lc_b := value_regular (V_rel_value h_b_vrel)
    exists (.abs τ₁ b)
    constructor
    · simp [-irred, -open₀]
      constructor
      · apply lc.abs
        · intro x hx
          simp
          have := var_open_rec_lc (x := x) h_lc_b 0
          rw [this]
          assumption
        · exists ∅
      · intro v h_v_vrel h_closed_v t' h_mstep_b h_irred
        have := open_rec_lc (v := v) h_lc_b 0
        simp [this] at h_mstep_b
        have := irred_reds_refl (V_rel_irred h_b_vrel) h_mstep_b
        subst this
        assumption
    · simpa

lemma fv_subset_open : ∀ u t, fv t ⊆ fv (open₀ u t) := by
  intro _ t _ hx
  unfold open₀
  generalize 0 = k
  induction t generalizing k with
  | T | F | bvar =>
    contradiction
  | fvar | abs => simp_all
  | app _ _ ih₁ ih₂ =>
    simp [fv] at hx ⊢
    cases hx with
    | inl h =>
      left
      exact ih₁ h k
    | inr h =>
      right
      exact ih₂ h k
  | ite _ _ _ ih₁ ih₂ ih₃ =>
    simp [fv] at hx ⊢
    rcases hx with h₁ | h₂ | h₃
    · left
      exact ih₁ h₁ k
    · right; left
      exact ih₂ h₂ k
    · right; right
      exact ih₃ h₃ k

lemma open_fv_rev : closed (open₀ u t) → closed t := by
  intro h_closed
  have := fv_subset_open u t
  simp_all

lemma G_rel_multi_subst_fv : (Γ ⊢ t : τ) →
  ∀ γ ∈ 𝒢⟦Γ⟧, closed γ̂(t) := by
  intro h_syn γ h_γ_grel
  have h_fv := typing_closed h_syn

  induction h_syn with
  | T | F => simp
  | var h =>
    simp_all [-multi_subst_func]
    exact G_rel_multi_subst_closed γ h_γ_grel h
  | abs h ih =>
    clear Γ t τ
    rename_i t τ₁ τ₂ Γ
    simp
    obtain ⟨x, hx⟩ := pick_fresh_constr (dom Γ ∪ fv t)
    obtain hx_and := Finset.notMem_union.mp hx

    -- This is what I don't like about the proof, feels disconnected from
    -- the rest of the proof.
    have ⟨v, h_v_vrel, h_closed_v⟩ := make_V0 τ₁

    let γ' := γ[⟨x, hx_and.1⟩ ↦ v : τ₁]
    have : γ' ∈ 𝒢⟦⟨(x, τ₁) :: Γ.1, ok.cons Γ.2 hx_and.1⟩⟧ := by
      simp only [G_rel, Set.mem_setOf_eq]
      exists γ; exists v
    have ih' := ih x hx_and γ' this (typing_closed (h x hx_and))

    have := subst_lemma (τ := τ₁) (x := ⟨x, hx_and.1⟩)
                        ⟨h_γ_grel, hx_and.2, h_v_vrel, h_closed_v⟩
    rw [←this, closed] at ih'
    have := fv_subset_open v γ̂(t)
    rw [ih'] at this
    exact Finset.subset_empty.mp this
  | app h₁ h₂ ih₁ ih₂ =>
    simp
    exact ⟨ih₁ γ h_γ_grel (typing_closed h₁),
           ih₂ γ h_γ_grel (typing_closed h₂)⟩
  | ite h₁ h₂ h₃ ih₁ ih₂ ih₃ =>
    simp
    exact ⟨ih₁ γ h_γ_grel (typing_closed h₁),
           ih₂ γ h_γ_grel (typing_closed h₂),
           ih₃ γ h_γ_grel (typing_closed h₃)⟩

lemma ite_must_take_branch :
  (t ⟶* t') →
  (t = .ite t₁ t₂ t₃) →
  irred t' →
  ¬ (∃ t₁', t' = .ite t₁' t₂ t₃) →
  (t₁ ⟶* T) ∨ (t₁ ⟶* F) := by
  intro h_mstep

  -- Stronger IH that works on any t that is an ITE.
  induction h_mstep generalizing t₁ t₂ t₃ with
  | refl h_lc_t =>
    intro h_t_eq_ite _ h_t'_not_ite
    exfalso
    apply h_t'_not_ite ⟨t₁, h_t_eq_ite⟩
  | trans h_step h_trans ih =>
    intro h_t_eq_ite h_irred_res h_res_not_ite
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

lemma irred_ite_irred_guard : lc (.ite t₁ t₂ t₃) ∧ irred (.ite t₁ t₂ t₃) →
  irred t₁ := by
  intro ⟨h_lc, h_irred⟩
  rw [irred, not_exists] at h_irred ⊢
  intro t₁' h_step
  cases h_lc
  rename_i _ h_lc_t₂ h_lc_t₃
  have := Cbv.ite h_step h_lc_t₂ h_lc_t₃
  exact h_irred (.ite t₁' t₂ t₃) this

lemma ite_steps_guard_steps : (t ⟶* t') →
  (t = .ite t₁ t₂ t₃) ∧ (t' = .ite t₁' t₂ t₃) ∧ irred t' →
  ∃ t₁'', (t₁ ⟶* t₁'') ∧ irred t₁'' := by
  intro h_mstep
  induction h_mstep generalizing t₁ t₁' with
  | refl h =>
    intro ⟨_, _, h_irred⟩
    subst_eqs
    exists t₁
    constructor
    · apply star.refl
      cases h
      assumption
    · exact irred_ite_irred_guard ⟨h, h_irred⟩
  | trans h_step h_trans ih =>
    clear t t'
    intro ⟨h_t_eq, h_t''_eq, h_irred⟩
    rename_i t t' t''
    subst_eqs

    cases h_step with
    | ite h_step_t₁' _ _ =>
      rename_i t₁'' _ _
      have ⟨res, h_res, h_irred_res⟩ := ih (t₁ := t₁'') (t₁' := t₁') ⟨rfl, rfl, h_irred⟩
      exists res
      constructor
      · exact star.trans h_step_t₁' h_res
      · exact h_irred_res
    | ite_true =>
      exists .T
      constructor
      · exact star.refl lc.T
      · exact value_irred (value.T)
    | ite_false =>
      exists .F
      constructor
      · exact star.refl lc.F
      · exact value_irred (value.F)

lemma ite_steps_irred_guard_steps_irred : .ite t₁ t₂ t₃ ⟶* t' ∧ irred t' →
  ∃ t₁', t₁ ⟶* t₁' ∧ irred t₁' := by
  intro ⟨h_mstep, h_irred⟩

  -- Does ite t₁ t₂ t₃ get stuck in an ite form?
  by_cases h : ∃ t₁', t' = .ite t₁' t₂ t₃
  · obtain ⟨t₁', h_eq_t₁'⟩ := h
    exact ite_steps_guard_steps (t₂ := t₂) (t₃ := t₃) (t₁ := t₁) (t₁' := t₁') (t' := t')
                                h_mstep ⟨rfl, h_eq_t₁', h_irred⟩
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

lemma app_irred_func_irred : lc (.app t₁ t₂) ∧ irred (.app t₁ t₂) → irred t₁ := by
  intro ⟨h_lc, h_irred⟩
  rw [irred, not_exists] at h_irred ⊢
  intro t₁' h_step
  cases h_lc
  rename_i _ h_lc_t₂
  have := Cbv.app_1 h_step h_lc_t₂
  exact h_irred (.app t₁' t₂) this

lemma app_mstep_irred_func_mstep_irred : (t ⟶* t') →
  (t = .app t₁ t₂) ∧ irred t' →
  ∃ t₁', t₁ ⟶* t₁' ∧ irred t₁' := by
  intro h_mstep
  induction h_mstep generalizing t₁ with
  | refl h_lc =>
    intro ⟨_, h_irred⟩
    subst_eqs
    exists t₁
    constructor
    · apply star.refl
      cases h_lc
      assumption
    · exact app_irred_func_irred ⟨h_lc, h_irred⟩
  | trans h_step h_trans ih =>
    clear t t'
    rename_i t t' t''
    intro ⟨h_t_eq, h_irred⟩
    subst_eqs

    cases h_step with
    | reduce h_body h_val =>
      rename_i t τ
      exists (.abs τ t)
      constructor
      · exact star.refl (lc_abs_iff_body.mpr h_body)
      · apply value_irred (value.abs h_body)
    | app_1 h_step_t₁' h_lc_t₂ =>
      rename_i t₁'
      have ⟨res, h_step_res, h_irred_res⟩ := ih (t₁ := t₁') ⟨rfl, h_irred⟩
      exists res
      constructor
      · exact star.trans h_step_t₁' h_step_res
      · exact h_irred_res
    | app_2 h_val_t₁ _ =>
      exists t₁
      constructor
      · exact star.refl (value_regular h_val_t₁)
      · exact value_irred h_val_t₁

lemma app_irred_arg_irred : irred (.app t₁ t₂) ∧ value t₁ → irred t₂ := by
  intro ⟨h_irred, h_val_t₁⟩
  rw [irred, not_exists] at h_irred ⊢
  intro t₂' h_step
  have := Cbv.app_2 h_val_t₁ h_step
  exact h_irred (.app t₁ t₂') this

lemma app_steps_irred_arg_steps_irred : (t ⟶* t') →
  (t = .app t₁ t₂) ∧ irred t' ∧ value t₁ →
  ∃ t₂', t₂ ⟶* t₂' ∧ irred t₂' := by
  intro h_mstep

  induction h_mstep generalizing t₂ with
  | refl h_lc =>
    intro ⟨_, _⟩
    subst_eqs
    exists t₂
    constructor
    · apply star.refl
      cases h_lc
      assumption
    · apply app_irred_arg_irred
      assumption
  | trans h_step h_trans ih =>
    clear t t'
    rename_i t t' t''
    intro ⟨h_eq, h_irred_t'', h_val_t₁⟩
    subst_eqs

    cases h_step with
    | reduce _ h_val =>
      -- If we are ready to apply the reduce rule, t₂ must have already been
      -- a value.
      exists t₂
      constructor
      · exact star.refl (value_regular h_val)
      · exact value_irred h_val
    | app_1 h_step_t₁' h_lc_t₂ =>
      -- This is impossible, since we know t₁ is already a value, app_1 is no
      -- way applicable.
      rename_i t₁'
      exfalso
      have := value_irred h_val_t₁
      rw [irred, not_exists] at this
      exact this t₁' h_step_t₁'
    | app_2 h_val_t₁ h_step_t₂' =>
      -- We are in the stage of "keep applying the app_2 rule", then assemble
      -- t₂ ⟶ t₂' with t₂' ⟶* res (the rest of the reduction sequence, from
      -- the inductive hypothesis).
      rename_i _ t₂'
      have ⟨res, h_step_res, h_irred_res⟩ := ih (t₂ := t₂') ⟨rfl, h_irred_t'', h_val_t₁⟩
      exists res
      constructor
      · exact star.trans h_step_t₂' h_step_res
      · exact h_irred_res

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

lemma cbv_preserves_closed : closed t ∧ (t ⟶ t') → closed t' := by
  intro ⟨h_closed, h_step⟩
  induction h_step with
  | reduce h_body h_value_a =>
    rename_i b u _
    simp only [fv, closed] at h_closed ⊢
    rw [Finset.union_comm] at h_closed
    have := open_fv u b
    rw [h_closed] at this
    simpa
  | app_1 _ _ ih | app_2 _ _ ih =>
    simp only [fv, closed] at h_closed ⊢
    have ⟨h_closed_t₁, h_closed_t₂⟩ := Finset.union_eq_empty.mp h_closed
    apply Finset.union_eq_empty.mpr
    first | exact ⟨ih h_closed_t₁, h_closed_t₂⟩
          | exact ⟨h_closed_t₁, ih h_closed_t₂⟩
  | ite _ _ _ ih =>
    simp only [fv, closed] at h_closed ⊢
    have ⟨h_closed_t₁_t₂, h_closed_t₃⟩ := Finset.union_eq_empty.mp h_closed
    have ⟨h_closed_t₁, h_closed_t₂⟩ := Finset.union_eq_empty.mp h_closed_t₁_t₂
    apply Finset.union_eq_empty.mpr ⟨Finset.union_eq_empty.mpr ⟨ih h_closed_t₁,
                                                                h_closed_t₂⟩,
                                     h_closed_t₃⟩
  | ite_true | ite_false =>
    simp only [fv, closed] at h_closed ⊢
    have ⟨h_closed_t₁_t₂, h_closed_t₃⟩ := Finset.union_eq_empty.mp h_closed
    have ⟨h_closed_t₁, h_closed_t₂⟩ := Finset.union_eq_empty.mp h_closed_t₁_t₂
    first | exact h_closed_t₂ | exact h_closed_t₃

lemma cbv_star_preserves_closed : closed t ∧ (t ⟶* t') → closed t' := by
  intro ⟨h_closed, h_mstep⟩
  induction h_mstep with
  | refl => assumption
  | trans h_step h_trans ih =>
    have := cbv_preserves_closed ⟨h_closed, h_step⟩
    exact ih this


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
    intro _ ⟨h_mstep, _⟩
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
    intro t' h_mstep_irred_t'
    obtain ⟨t₁', h_mstep_irred_t₁'⟩ := ite_steps_irred_guard_steps_irred h_mstep_irred_t'
    have h_t₁'_vrel := ih₁ t₁' h_mstep_irred_t₁'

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
      exact ih₂ t' ⟨this, h_mstep_irred_t'.2⟩
    · rw [h_t₁'_F] at h_mstep_irred_t₁'
      have h_mstep_g := ite_reds ⟨lc.ite h_lc_t₁ h_lc_t₂ h_lc_t₃, h_mstep_irred_t₁'.1⟩
      have h_mstep_thn := ite_reds_false (lc.ite lc.F h_lc_t₂ h_lc_t₃)
      have := reds_trans ⟨h_mstep_g, h_mstep_thn⟩
      have := reds_midway h_mstep_irred_t' this
      exact ih₃ t' ⟨this, h_mstep_irred_t'.2⟩
  | var h_x_in_Γ =>
    clear Γ t τ
    rename_i Γ x τ
    suffices h_q : γ̂(.fvar x) ∈ 𝒱⟦τ⟧
    · simp only [E_rel, Set.mem_setOf_eq]
      intro t' ⟨h_mstep, _⟩
      have := irred_reds_refl (V_rel_irred h_q) h_mstep
      subst this
      exact h_q
    exact G_rel_multi_subst_value γ h_γ_grel h_x_in_Γ
  | abs h ih =>
    clear Γ t τ
    rename_i b τ₁ τ₂ Γ

    obtain ⟨x, hx⟩ := pick_fresh_constr (dom Γ ∪ fv b)
    obtain ⟨hx_notin_dom_Γ, hx_notin_fv_b⟩  := Finset.notMem_union.mp hx

    simp only [E_rel, Set.mem_setOf_eq, multi_subst_func]
    intro t' ⟨h_mstep, _⟩

    have h_t'_eq_abs : t' = (.abs τ₁ γ̂(b)) := by
      cases h_mstep <;> trivial
    subst h_t'_eq_abs

    simp only [V_rel, Set.mem_setOf_eq]
    constructor
    · exact (cbv_star_regular h_mstep).1
    · exists γ̂(b)
      simp only [true_and]

      intro v ⟨h_v_vrel, h_closed_v⟩
      have := subst_lemma (τ := τ₁) (x := ⟨x, hx_notin_dom_Γ⟩)
                          ⟨h_γ_grel, hx_notin_fv_b, h_v_vrel, h_closed_v⟩
      rw [this]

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

    rw [E_rel, Set.mem_setOf_eq] at ih_f ih_a ⊢
    intro t' ⟨h_mstep_t', h_irred_t'⟩

    have ⟨f', h_mstep_irred_f'⟩ :=
      app_mstep_irred_func_mstep_irred h_mstep_t' ⟨rfl, h_irred_t'⟩
    have h_f'_vrel := ih_f f' h_mstep_irred_f'

    have h_mstep_func := app_reds_func ⟨(cbv_star_regular h_mstep_t').1,
                                        h_mstep_irred_f'.1⟩
    have h_val_f' := V_rel_value h_f'_vrel
    have := reds_midway ⟨h_mstep_t', h_irred_t'⟩ h_mstep_func
    have ⟨a', h_mstep_irred_a'⟩ :=
      app_steps_irred_arg_steps_irred this ⟨rfl, h_irred_t', h_val_f'⟩
    have h_a'_vrel := ih_a a' h_mstep_irred_a'

    have h_f'_vrel_copy := h_f'_vrel
    rw [V_rel, Set.mem_setOf_eq] at h_f'_vrel_copy
    have ⟨h_lc_f', b, h_f'_eq_lam_b, h_b⟩ := h_f'_vrel_copy

    have : closed a' := by
      have := G_rel_multi_subst_fv h_syn_a γ h_γ_grel
      exact cbv_star_preserves_closed ⟨this, h_mstep_irred_a'.1⟩
    have h_res_erel := h_b a' ⟨h_a'_vrel, this⟩
    rw [E_rel, Set.mem_setOf_eq] at h_res_erel
    specialize h_res_erel t'

    rw [multi_subst_func] at h_mstep_t'
    suffices h_q : .app γ̂(f) γ̂(a) ⟶* open₀ a' b
    · exact h_res_erel ⟨reds_midway ⟨h_mstep_t', h_irred_t'⟩ h_q,
                        h_irred_t'⟩

    have h_mstep_arg := app_reds_arg ⟨(cbv_star_regular h_mstep_func).2,
                                      h_mstep_irred_a'.1,
                                      h_val_f'⟩
    have h_val_a' := V_rel_value h_a'_vrel
    have h_mstep_app : .app f' a' ⟶* open₀ a' b := by
      apply cbv_cbv_star
      subst h_f'_eq_lam_b
      exact Cbv.reduce (lc_abs_iff_body.mp (value_regular h_val_f'))
                       h_val_a'

    exact reds_trans ⟨reds_trans ⟨h_mstep_func, h_mstep_arg⟩, h_mstep_app⟩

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
    have h_v : t' ∈ 𝒱⟦τ⟧ := h_sem t' h_mstep h_irred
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
