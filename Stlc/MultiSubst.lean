import Stlc.Stlc
import Stlc.Context
import Stlc.OpenClosing
import Stlc.Semantics


open Cx
open Tm

/-!
# Multiple Substitutions

The locally-nameless representation paper only mentioned briefly about multi-
substitutions:

> The definition of substitution can be generalized so as to support
> multi-substitutions, where several names are substituted in the same time.
> Such a multi-substitution function is parameterized by a map from variable
> names to terms.
>
> -- Ch. 3.5 Free Variables and Substitution

The multiple substitutions related definitions in this file are based on the
description in PFPL and Elif's implementation.

> A closing substitution γ for the typing context Γ = x₁ : τ₁, … , xₙ : τₙ is a
> finite function assigning closed expressions e₁ : τ₁, …, eₙ : τₙ to x₁, …, xₙ,
> respectively.  We write γ̂(e) for the substitution [e₁, …, eₙ/x₁, …, xₙ]e, and
> write γ : Γ to mean that if x : τ occurs in Γ, then there exists a closed
> expression e such that γ(x) = e and e : τ.
>
> -- PFPL, p. 438, Closing Substitution, (Ch. 49.2 Strong Equivalence)

> An expression substitution γ for a context Γ, written γ : Γ, is a substitution
> of a closed expression γ(x) : Γ(x) to each variable x ∈ dom(Γ).  An expression
> substitution γ : Γ induces a substitution function γ̂, defined by the equation
>
>  γ̂(e) = [γ(x₁), …, γ(xₙ)/x₁, …, xₙ]e
>
> where the domain of Γ consists of the variables x₁, …, xₙ.
>
> -- PFPL, p. 458, Expression Substitution, (ch 48.3 Logical Equivalence)

Apparently, the typing context Γ in the above discussion is presupposed to be
well-formed (no duplicate names), otherwise the closed expression γ(x) : Γ(x)
cannot be determined.

According to Principles of Dependent Type Theory, one of the four basic
judgments in type theory is:

> Δ ⊢ γ : Γ, presupposing ⊢ Δ cx and ⊢ Γ cx, asserts that γ is a substitution
> from Δ to Γ.

which makes it clear that the multi-substitution for ∅ ⊢ γ : Γ presupposes the
well-formedness of ∅ and Γ.
-/


/--
Multiple Substitution (Closing Substitution)

Note that this definition accepts assignment terms that are open, like
singleton substitution.  The property that all terms in the mapping are closed
terms is defined by the logical relation of well-behaved substitutions.
-/
@[simp] def multi_subst (Γ : Cx_wf) := dom Γ → Tm

/--
Multi-Substitution Function

Quick comment:
In many occasions, people use {v // value v} → Tm for substitution functions
under CBV.  However, this need not be reinfornced in the definition of the
substitution functions, but instead is baked into the CBV semantics.
-/
@[simp]
def Tm.multi_subst_func {L : Finset ℕ} (γ : L → Tm) : Tm → Tm
  | .bvar i => .bvar i
  | .fvar x => if h : x ∈ L then γ ⟨x, h⟩ else (.fvar x)
  | .app t₁ t₂ => .app (multi_subst_func γ t₁) (multi_subst_func γ t₂)
  | .abs τ t' => abs τ (multi_subst_func γ t')
  | .T => .T
  | .F => .F
  | .ite t₁ t₂ t₃ => ite (multi_subst_func γ t₁)
                         (multi_subst_func γ t₂)
                         (multi_subst_func γ t₃)

notation:max γ "̂(" t ")" => multi_subst_func γ t


/--
Substitution Extension

Given a multiple substitution γ for the typing context Γ, we extend it with a
new mapping from x to a closed expression u : τ, where x is not in Γ, written
γ[x ↦ u], resulting a new substitution function γ' for the well-formed typing
context Γ, (x : τ).
-/
@[simp]
def extend_multi_subst {Γ : Cx_wf}
  (γ : multi_subst Γ) (u : Tm) (x : {x // x ∉ dom Γ}) (τ : Ty) :
  multi_subst ⟨(x ∶ τ) :: Γ, ok.cons Γ.2 x.2⟩
  | ⟨vx', hx'⟩ => if h : vx' = x
                  then u
                  else γ ⟨vx', by simp at hx'; tauto⟩
notation:max γ "[" x " ↦ " u " : " τ "]" => extend_multi_subst γ u x τ


@[simp]
def empty_multi_subst : multi_subst ⟨⬝, ok.nil⟩ :=
  fun ⟨x, h⟩ => absurd h (Finset.notMem_empty x)

notation "∅ₛ" => empty_multi_subst
notation "idₛ" => multi_subst_func ∅ₛ


/-
Extending a multi-substitution `γ` with a new map from `x` to `u` and apply it
to the term `t` is equivalent to applying `γ` to the term after singleton
substitution `[u/x]t`.

  γ[x ↦ u](t) ≡ γ̂([u/x]e)
-/
-- lemma multi_subst_subst {Γ : Cx_wf} :
--   ∀ (γ : multi_subst Γ) (x : {x // x ∉ dom Γ.1}),
--     t.multi_subst_func γ[x ↦ u : τ] = γ̂([u//x.1](t)) := by
--   obtain ⟨v_Γ, p_Γ⟩ := Γ
--   rintro γ ⟨v_x, p_x⟩
--   induction t with
--   | T | F | bvar => simp
--   | _ => sorry


/--
Applying an empty substitution `∅ₛ` to a term `t` always results the term `t`.

  idₛ(t) ≡ t
-/
@[simp]
lemma subst_id : idₛ t = t := by
  induction t <;> simp_all

@[simp]
lemma subst_T (γ : multi_subst Γ) : γ̂(⟪ true ⟫) = ⟪ true ⟫ := by
  simp_all
@[simp]
lemma subst_F (γ : multi_subst Γ) : γ̂(⟪ false ⟫) = ⟪ false ⟫ := by
  simp_all

/-! # Some Lemmas -/

open Tm

lemma multi_subst_lc (γ : multi_subst Γ) : lc t → lc (γ̂(t)) := by
  sorry


/-! # Tests -/

example : multi_subst ⟨[], ok.nil⟩ = ((∅ : Finset ℕ) → Tm) := by
  simp

example : ⟪#1⟫.multi_subst_func
  empty_multi_subst[⟨1, by simp⟩ ↦ ⟪true⟫ : Ty.bool] = ⟪true⟫ := by
  simp


/-!
# Failed Attempt

This definition of substitution extension tries to decouple from the associated
context, and is characterized as "a mapping from a *random* finite set of names
to their assigned terms".

However, this definition complicates the proof and cannot do the simplification
for even the simplest lemmas, e.g.,

example : ⟪#1⟫.multi_subst_func (extend_multi_subst ∅ₛ 1 .T) = ⟪true⟫ := by
  simp
  -- Doesn't complete the proof
-/
-- def multi_subst (L : Finset ℕ) := L → Tm
-- @[simp]
-- def empty_subst_func : multi_subst ∅ := fun ⟨x, h⟩ => absurd h (Finset.notMem_empty x)
-- notation "∅ₛ" => empty_subst_func
-- @[simp]
-- def extend_multi_subst :
--   (γ : multi_subst L) → (x : ℕ) → (v : Tm) → multi_subst (L ∪ {x}) := by
--   intros
--   unfold multi_subst
--   simp
--   intro
--   trivial
