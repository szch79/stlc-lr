import Stlc.Stlc
import Stlc.Context
import Stlc.Typing
import Stlc.Semantics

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
