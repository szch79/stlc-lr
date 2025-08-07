import Mathlib
import Stlc.Stlc

/--
Using `abbrev` to allow list operations like `(x ∶ τ) ∈ Γ`.
-/
abbrev Cx : Type := List (ℕ × Ty)

namespace Cx

/-
Use \: to distinguish from Lean's type annotation.
-/
notation x " ∶ " τ => ((x : ℕ), (τ : Ty))

@[simp]
def dom : Cx → Finset ℕ
  | [] => ∅
  | (x ∶ _) :: E' => {x} ∪ dom E'

/--
Well-Formedness of Context

Enforcing that bindings do not reuse names that are already in the domain of
the environment.

----  OK-NIL
ok ∅

ok E    x ∉ dom(E)
------------------  OK-CONS
   ok(E, x : T)
-/
inductive ok : Cx → Prop where
  | nil : ok []
  | cons : ok E → x ∉ dom E → ok ((x ∶ T) :: E)

abbrev Cx_wf := {Γ // ok Γ}

@[simp] def empty_cx_wf : Cx_wf := ⟨[], ok.nil⟩

notation "⬝" => empty_cx_wf

/--
Context Lookup

(Not defined in the paper, based on Elif's implementation, and it seems
unnecessary lol.)

For x ∈ dom Γ, the lookup function is defined recursively as:

             lookup ∅ x ≡ (contradicts x ∈ dom Γ)
   lookup (Γ', x : τ) x ≡ x
  lookup (Γ', x' : τ) x ≡ lookup Γ' x
-/
@[simp]
def lookup (Γ : Cx) (x : dom Γ) : Ty :=
  match Γ, x with
  | [], ⟨x, hx⟩ => by
    unfold dom at hx
    contradiction
  | (x ∶ τ) :: Γ', ⟨x', hx⟩ =>
    if h_if : x' = x then τ
    else lookup Γ' ⟨x', by simpa [dom, h_if] using hx⟩

end Cx


/-! # Tests -/

open Cx

#check 1 ∶ Ty.bool

example : ((1 ∶ Ty.bool) ∈ [(1, Ty.bool)]) := by
  simp
example : ((1 ∶ Ty.bool)) ∉ ([] : Cx) := by
  simp
example : (1 ∉ dom []) := by
  simp

example : lookup [(1, Ty.bool)] ⟨1, by simp⟩ = Ty.bool := by
  simp
