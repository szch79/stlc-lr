import Lean
import Stlc.Stlc
import Stlc.OpenClosing
import Stlc.Context

open Lean Elab Command Term Meta

open Cx
open Tm

/-
4.2 Quantification of Free Variable Names

∀ x ∉ L   E, x : T₁ ⊢ tˣ : T₂
-----------------------------
     E ⊢ abs t : T₁ → T₂

Introduction lemma
- x ∉ fv(t) ∪ dom(E)
- E, x : T₁ ⊢ tˣ : T₂
→ E ⊢ abs t : T₁ → T₂

Renaming lemma
p. 16
-/


/-! # Simply-typed λ-calculus -/

/--
Typing judgments

     ok Γ
---------------  TYPING-TRUE
Γ ⊢ true : Bool

     ok Γ
----------------  TYPING-FALSE
Γ ⊢ false : Bool

ok Γ    (x : τ) ∈ Γ
-------------------  TYPING-VAR
  Γ ⊢ fvar x : τ

Γ ⊢ t₁ : τ₁ → τ₂    Γ ⊢ t₂ : τ₁
-------------------------------  TYPING-APP
      Γ ⊢ app t₁ t₂ : τ₂

∀ x ∉ L    Γ, x : τ₁ ⊢ tˣ : τ₂
------------------------------  TYPING-ABS
      Γ ⊢ abs t : τ₁ → τ₂

Γ ⊢ t₁ : Bool    Γ ⊢ t₂ : τ    Γ ⊢ t₃ : τ
-----------------------------------------  TYPING-ITE
     Γ ⊢ if t₁ then t₂ else t₃ : τ


For the abstraction rule (ch. 4.2), the name `x` should be fresh from `t` and
the domain of `Γ`.  There are two ways of representing the freshness in the
abstraction rule besides the one above that is based on a cofinite
quantification:

- TYPING-ABS-EXISTENTIAL:

x ∉ fv t ∪ dom Γ    Γ, x : τ₁ ⊢ tˣ : τ₂
---------------------------------------
        Γ ⊢ abs t : τ₁ → τ₂

This form is convenient as an introduction form, since we only need to type
check for one fresh name.  However conversely, the elimination form is weak
since the assumption only tells about the sufficiency of one particular fresh
name.

- TYPING-ABS-UNIVERSAL:

∀ x ∉ fv t ∪ dom Γ. Γ, x : τ₁ ⊢ tˣ : τ₂
---------------------------------------
        Γ ⊢ abs t : τ₁ → τ₂

This form is convenient as an elimination form, since its assumption is strong.
Yet, proving it for the introduction is not as handy.

∀ x ∉ L    Γ, x : τ₁ ⊢ tˣ : τ₂
------------------------------  TYPING-ABS
      Γ ⊢ abs t : τ₁ → τ₂
The cofinite rule is a compromise between the existential rule and the
universal rule.

The reason why I don't want to use the cofinite rule is because it forces the
context well-formedness to be admissible, instead of in the definition.  The
cofinite rule pushes obligation of proving that x ∉ dom Γ to outside,
therefore we are not able to show well-formedness of the extended context.
-/
inductive typing : Cx_wf → Tm → Ty → Prop where
  | T : typing Γ .T .bool
  | F : typing Γ .F .bool
  | var : (x ∶ τ) ∈ Γ.1 → typing Γ (.fvar x) τ
  | app : typing Γ t₁ (.arr τ₁ τ₂) → typing Γ t₂ τ₁ → typing Γ (.app t₁ t₂) τ₂
  -- This is actually the universal rule, with some changes to make proofs easier.
  | abs {Γ : Cx_wf} : (∀ x : ℕ, (h : x ∉ dom Γ ∧ x ∉ fv t) →
      typing ⟨(x ∶ τ₁) :: Γ, ok.cons Γ.2 h.1⟩ (v_open₀ x t) τ₂) →
      typing Γ (.abs τ₁ t) (.arr τ₁ τ₂)
  | ite : typing Γ t₁ .bool → typing Γ t₂ τ → typing Γ t₃ τ →
      typing Γ (.ite t₁ t₂ t₃) τ

-- The cofinite definition
-- inductive typing : Cx → Tm → Ty → Prop where
--   | T : ok Γ → typing Γ .T .bool
--   | F : ok Γ → typing Γ .F .bool
--   | var : ok Γ → (x ∶ τ) ∈ Γ → typing Γ (.fvar x) τ
--   | app : typing Γ t₁ (.arr τ₁ τ₂) → typing Γ t₂ τ₁ → typing Γ (.app t₁ t₂) τ₂
--   | abs : ∀ L : Finset ℕ,
--       (∀ x ∉ L, typing ((x ∶ τ₁) :: Γ) (v_open₀ x t) τ₂) →
--       typing Γ (.abs τ₁ t) (.arr τ₁ τ₂)
--   | ite : typing Γ t₁ .bool → typing Γ t₂ τ → typing Γ t₃ τ →
--       typing Γ (.ite t₁ t₂ t₃) τ


notation Γ " ⊢ " t " : " τ => typing Γ t τ


/-
Note that this is only saying that `t` is well-formed, but it can definitely be
an open term, since Γ need not be empty.
-/
lemma typing_regular : (Γ ⊢ t : τ) → lc t := by
  intro h_ty
  induction h_ty with
  | T | F | var | app | ite =>
    first | apply lc.T | apply lc.F | apply lc.var
          | apply lc.app <;> assumption
          | apply lc.ite <;> assumption
  | abs _ ih =>
    clear Γ t τ
    rename_i t _ _ Γ _
    apply lc_abs_iff_body.mpr
    exists dom Γ ∪ fv t
    intro x hx
    obtain hx_and := Finset.notMem_union.mp hx
    exact ih x hx_and

-- lemma typing_subst' : {Γ Δ : Cx_wf} {x : {x // x ∉ dom Γ}} :
--   (⟨Δ ++ (x ∶ τ') :: Γ, ok.cons Γ.2 x.2⟩)


/--
Substitution lemma of preservartion.  (ch. 6.2 Substitution Lemma for λ⟶).
-/
lemma typing_subst {Γ : Cx_wf} {x : {x // x ∉ dom Γ}} :
  (⟨(x ∶ τ') :: Γ, ok.cons Γ.2 x.2⟩ ⊢ t : τ) ∧ (Γ ⊢ v : τ') →
  Γ ⊢ [v // x](t) : τ := by
  intro ⟨h_syn_t, h_syn_v⟩

  sorry


/-
This is the regularity lemma in the paper, based on the definition in which
context well-formness is an admissible property of the typing judgment under
the cofinite definition.

The regularity lemma associated with this judgment states that whenever a typing
relation “Γ ⊢ t : τ” holds, E is a well-formed environment and t is a locally
closed term.  The proof of this lemma is straightforward by induction.
(p. 20)
-/
-- lemma typing_regular : (Γ ⊢ t : τ) → ok Γ ∧ lc t := by
--   intro h_ty
--   induction h_ty with
--   | T | F | var
--   | app _ _ ih₁ ih₂ | ite _ _ _ ih₁ ih₂ ih₃ =>
--     constructor
--     · simp_all
--     · (first | apply lc.T | apply lc.F | apply lc.var
--              | apply lc.app ih₁.2 ih₂.2
--              | apply lc.ite ih₁.2 ih₂.2 ih₃.2)
--   | abs L h ih =>
--     constructor
--     · obtain ⟨x, hx⟩ := pick_fresh_constr L
--       cases (ih x hx).1
--       assumption
--     · apply lc_abs_iff_body.mpr
--             ⟨L, by intro x hx; exact (ih x hx).2⟩


/-! # Tests -/

example : ⬝ ⊢ ⟪true⟫ : .bool := by
  apply typing.T
