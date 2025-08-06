import Stlc.Stlc
import Stlc.OpenClosing

open Tm

/-! # 5.1 Small-Step Reductions on λ-terms -/


/--
Value predicate

   body t
-------------  VALUE-ABS
value (abs t)

-------  VALUE-T
value T

------- VALUE-F
value F

Note: this definition does allow open terms to be values.
-/
inductive value : Tm → Prop where
  | abs : body t → value (.abs τ t)
  | T : value .T
  | F : value .F

/--
An example of an open lambda term proved to be a value.
-/
example : value ⟪ λ Bool. #0 ⟫ := by
  apply value.abs
  simp
  exists ∅
  simp
  apply lc.var


/--
Call-by-value reduction predicate

    body t   value u
------------------------  CBV-REDUCE
app (abs t) u -->_cbv tᵘ

   t₁ -->_cbv t₁'   lc t₂
----------------------------  CBV-APP-1
app t₁ t₂ -->_cbv app t₁' t₂

 value t₁    t₂ -->_cbv t₂'
----------------------------  CBV-APP-2
app t₁ t₂ -->_cbv app t₁ t₂'
-/
inductive Cbv : Tm → Tm → Prop where
  | reduce : body t → value u → Cbv (.app (.abs τ t) u) (open₀ u t)
  | app_1 : Cbv t₁ t₁' → lc t₂ → Cbv (.app t₁ t₂) (app t₁' t₂)
  | app_2 : value t₁ → Cbv t₂ t₂' → Cbv (.app t₁ t₂) (.app t₁ t₂')
  | ite : Cbv t₁ t₁' → lc t₂ → lc t₃ → Cbv (.ite t₁ t₂ t₃) (.ite t₁' t₂ t₃)
  | ite_true : lc t₂ → lc t₃ → Cbv (.ite .T t₂ t₃) t₂
  | ite_false : lc t₂ → lc t₃ → Cbv (.ite .F t₂ t₃) t₃

infix:99 " ⟶ " => Cbv -- \-->


/-! # Multiple-step Reductions on λ-terms -/

/--
Reflexive-transitive closure of Cbv

  lc t
--------  BIG-STAR-REFL
t -->* t

t --> t'    t' -->* t''
-----------------------  BETA-STAR-HEAD
       t -->* t''


This definition of multi-step reduction is different from the one in TaPL
(ex. 3.5.10) and the redex book (p. 9).  In these books, -->* is defined as:

  lc t
--------
t -->* t

 t --> t'
---------
t -->* t'

t -->* t'    t' -->* t''
------------------------
       t -->* t''

In particular, the third rule is important for egnormic proofs, and I decide
to prove it as a lemma.
-/
inductive Cbv.star : Tm → Tm → Prop where
  | refl : lc t → star t t
  | trans : Cbv t t' → star t' t'' → star t t''

infix:99 " ⟶* " => Cbv.star -- \-->

/--
Big-step reduction relatoin

value v
-------  BIG-STEP-VAL
 v ⇓ v

t₁ ⇓ abs t₃    t₂ ⇓ v₂    t₃ᵛ² ⇓ v₃
-----------------------------------  BIG-STEP-APP
          app t₁ t₂ ⇓ v₃
-/
inductive Cbv.big_step : Tm → Tm → Prop where
  | val : value v → big_step v v
  | app :
      big_step t₁ (.abs τ t₃) → big_step t₂ v₂ → big_step (open₀ v₂ t₃) v₃ →
      big_step (.app t₁ t₂) v₃
  | ite_true : big_step t₁ T → big_step t₂ v → big_step (.ite t₁ t₂ t₃) v
  | ite_false : big_step t₁ F → big_step t₃ v → big_step (.ite t₁ t₂ t₃) v

infix:99 " ⇓ " => Cbv.big_step -- \d=

/--
Mentioned briefly in the paper, "In the pure λ-calculus, only locally closed
abstraction are values", and needed for proving `cbv_regular`.
-/
lemma value_regular : value t → lc t := by
  intro h_val_t
  induction h_val_t with
  | T => apply lc.T
  | F => apply lc.F
  | abs h_body_t' => exact lc_abs_iff_body.mpr h_body_t'


lemma cbv_regular : (t ⟶ t') → lc t ∧ lc t' := by
  intro h_cbv
  induction h_cbv with
  | reduce h_body_t' h_val_u =>
    have h_lc_u := value_regular h_val_u
    constructor
    · apply lc.app (lc_abs_iff_body.mpr h_body_t') h_lc_u
    · exact open_lc ⟨h_body_t', h_lc_u⟩
  | app_1 h_step h_lc_t₂ ih =>
    obtain ⟨h_lc_t₁, h_lc_t₁'⟩ := ih
    constructor
    · apply lc.app h_lc_t₁ h_lc_t₂
    · apply lc.app h_lc_t₁' h_lc_t₂
  | app_2 h_val_t₁ h_step ih =>
    obtain ⟨h_lc_t₂, h_lc_t₂'⟩ := ih
    have h_lc_t₁ := value_regular h_val_t₁
    constructor
    · apply lc.app h_lc_t₁ h_lc_t₂
    · apply lc.app h_lc_t₁ h_lc_t₂'
  | ite h_step h_lc_t₂ h_lc_t₃ ih =>
    obtain ⟨h_lc_t₁, h_lc_t₁'⟩ := ih
    constructor
    · apply lc.ite h_lc_t₁ h_lc_t₂ h_lc_t₃
    · apply lc.ite h_lc_t₁' h_lc_t₂ h_lc_t₃
  | ite_true h_lc_t₂ h_lc_t₃ =>
    constructor
    · apply lc.ite (lc.T) h_lc_t₂ h_lc_t₃
    · exact h_lc_t₂
  | ite_false h_lc_t₂ h_lc_t₃ =>
    constructor
    · apply lc.ite (lc.F) h_lc_t₂ h_lc_t₃
    · exact h_lc_t₃

lemma cbv_star_regular : (t ⟶* t') → lc t ∧ lc t' := by
  intro h_cbv_star
  induction h_cbv_star with
  | refl => constructor <;> assumption
  | trans h_step _ ih =>
    exact ⟨(cbv_regular h_step).1, ih.2⟩

/-
Well-formedness cannot be proved for `ite_true` and `ite_false`.  I don't even
think they should be provable -- big-step semantics don't presuppose well-
formedness of terms.
-/
-- lemma NO_big_step_regular : (t ⇓ t') → lc t ∧ lc t' := by
--   intro h_bs
--   induction h_bs with
--   | val h_val_v =>
--     constructor <;> exact value_regular h_val_v
--   | app _ _ _ ih₁ ih₂ ih₃ =>
--     constructor
--     · apply lc.app ih₁.1 ih₂.1
--     · exact ih₃.2
--   | ite_true _ _ ih₁ ih₂ =>
--     constructor
--     · apply lc.ite
--       · exact ih₁.1
--       · exact ih₂.1
--       -- No information about t₃
--       · sorry
--     · exact ih₂.2
--   | ite_false _ _ ih₁ ih₂ =>
--     constructor
--     · apply lc.ite
--       · exact ih₁.1
--       -- No information about t₂
--       · sorry
--       · exact ih₂.1
--     · exact ih₂.2

lemma cbv_closed : (t ⟶ t') → closed t ∧ closed t' := by
  intro h_cbv
  induction h_cbv with
  | reduce h_body_t' h_val_u =>

    sorry
  | _ => sorry

/--
Confluence of β-reduction
-/

theorem beta_confluence : t ⟶* t₁ ∧ t ⟶* t₂ →
  ∃ t', t₁ ⟶* t' ∧ t₂ ⟶* t' := by
  sorry -- Out of scope, not gonna prove it :)





/-! # Tests -/

open Cbv

example : ⟪ (λ Bool. $0) true ⟫ ⟶ ⟪ true ⟫ := by
  apply Cbv.reduce
  · simp
    exists ∅
    intros
    apply lc.var
  · apply value.T

example : ⟪ (λ Bool. $0) true ⟫ ⇓ T := by
  apply big_step.app
  {
    apply big_step.val
    apply value.abs
    rw [body]
    use ∅
    intro x _
    rw [v_open₀, var_opening]
    simp
    apply lc.var
  }
  {
    apply big_step.val
    apply value.T
  }
  {
    rw [open₀, opening]
    simp
    apply big_step.val
    apply value.T
  }
