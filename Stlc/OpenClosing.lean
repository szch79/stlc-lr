import Mathlib.Tactic
import Stlc.Stlc

namespace Tm

/-! # Variable Opening and Closing

- 3.1 Variable Opening
- 3.2 Variable Closing
-/

/--
Variable Opening (Bound Variable to Free Variable)

Provide a fresh name `x` to open the abstraction.  The result of applying the
variable opening operation to `t` and `x` is a term, written `tˣ`, that
describes the body of the abstraction abs t.

Note that only dangling bound variables can be opened, therefore `var_opening`
has no effect on locally-closed terms.

v_open₀:
                   tˣ ≡ {0 → x} t

var_opening k:
        {k → x} (bvar i) ≡ if (i = k) then (fvar x) else (bvar i)
        {k → x} (fvar y) ≡ fvar y
     {k → x} (app t₁ t₂) ≡ app ({k → x} t₁) ({k → x} t₂)
         {k → x} (abs t) ≡ abs ({(k + 1) → x} t)
  {k → x} (ite t₁ t₂ t₃) ≡ ite ({k → x} t₁) ({k → x} t₂) ({k → x} t₃)
               {k → x} T ≡ T
               {k → x} F ≡ F
-/
@[simp]
def var_opening (k : ℕ) (x : ℕ) : Tm → Tm
  | .bvar i => if i = k then (.fvar x) else (.bvar i)
  | .fvar y => .fvar y
  | .app t₁ t₂ => .app (var_opening k x t₁) (var_opening k x t₂)
  | .abs τ b => .abs τ (var_opening (k + 1) x b)
  | .T => .T
  | .F => .F
  | .ite t₁ t₂ t₃ => .ite (var_opening k x t₁)
                          (var_opening k x t₂)
                          (var_opening k x t₃)
@[simp] def v_open₀ := var_opening 0

/--
Variable Closing (Free Variable to Bound Variable.)

Build an abstraction given its body.  The result of apply the variable closing
operation to `t` and a name `x` is a term, written ∖ˣt, in which the occurrences
of `x` in `t` are abstracted (no shadowing is allowed in local nameless
representation).

More precisely, all the free variables named `x` in `t` are replaced with a
bound variable whose indices are chosen in such a way that point to the outer
abstraction `abs ∖ˣt`.

v_close₀:
                  ∖ˣt ≡ {0 ← x} t

var_closing k:
     {k ← x} (bvar i) ≡ bvar i
     {k ← x} (fvar y) ≡ if (x = y) then (bvar k) else (fvar y)
  {k ← x} (app t₁ t₂) ≡ app ({k ← x} t₁) ({k ← x} t₂)
      {k ← x} (abs t) ≡ abs ({(k + 1) ← x} t)
  {k ← x} (ite t₁ t₂ t₃) ≡ ite ({k ← x} t₁) ({k ← x} t₂) ({k ← x} t₃)
               {k ← x} T ≡ T
               {k ← x} F ≡ F
-/
@[simp]
def var_closing (k : ℕ) (x : ℕ) : Tm → Tm
  | .bvar i => .bvar i
  | .fvar y => if x = y then (.bvar k) else (.fvar y)
  | .app t₁ t₂ => .app (var_closing k x t₁) (var_closing k x t₂)
  | .abs τ t => .abs τ (var_closing (k + 1) x t)
  | .T => .T
  | .F => .F
  | .ite t₁ t₂ t₃ => .ite (var_closing k x t₁)
                          (var_closing k x t₂)
                          (var_closing k x t₃)
@[simp] def v_close₀ := var_closing 0


/-! # Term Well-Formedness

- 3.3 Locally-Closed Terms
- 3.4 Restriction to Locally-Closed Terms
-/

/--
Locally-Closed Terms

The `lc` predicate characterizes terms that do not contain dangling bound
variables (bound variables that do not refer to any abstraction inside the
term).

-----------  LC-VAR
lc (fvar x)

lc t₁    lc t₂
--------------  LC-APP
lc (app t₁ t₂)

∃ L. ∀ x ∉ L    lc (bˣ)
-----------------------  LC-ABS
      lc (abs b)

----  LC-T
lc T

----  LC-F
lc F

lc t₁    lc t₂    lc t₃
-----------------------  LC-ITE
   lc (ite t₁ t₂ t₃)
-/
inductive lc : Tm → Prop where
  | var : lc (.fvar x)
  | app : lc t₁ → lc t₂ → lc (.app t₁ t₂)
  -- The paper used existential quantifier on L, but both Elif's implementation
  -- and the Rocq artifact used universal quantifier.
  -- The paper said "we consider that an abstraction abs t is locally closed if
  -- there exists a finite set of names L such that, for any name x not in L,
  -- the term tˣ is locally closed. (ch. 3.3 Locally-closed Terms)"
  -- The POPL paper stated the premise without quantifier:
  -- x ∉ fv t    term (tˣ)
  -- --------------------
  --      lc (abs t)
  -- But anyways, proof assistants don't allow existential quantifier here.
  | abs : ∀ L : Finset ℕ, (∀ x ∉ L, lc (v_open₀ x b)) → lc (.abs τ b)
  | T : lc .T
  | F : lc .F
  | ite : lc t₁ → lc t₂ → lc t₃ → lc (.ite t₁ t₂ t₃)

/--
Closed at Level k

(The recursive definition that is only for didact purpose.)

        lc_at k (bvar i) ≡ i < k
        lc_at k (fvar x) ≡ True
     lc_at k (app t₁ t₂) ≡ lc_at k t₁ ∧ lc_at k t₂
         lc_at k (abs b) ≡ lc_at (k + 1) b
  lc_at k (ite t₁ t₂ t₃) ≡ lc_at k t₁ ∧ lc_at k t₂ ∧ lc_at k t₃
               lc_at k T ≡ True
               lc_at k F ≡ True
-/
@[simp]
def lc_at (k : ℕ) : Tm → Prop
  | .bvar i => i < k
  | .fvar _ => True
  | .app t₁ t₂ => lc_at k t₁ ∧ lc_at k t₂
  | .abs _ b => lc_at (k + 1) b
  | .T | .F => True
  | .ite t₁ t₂ t₃ => lc_at k t₁ ∧ lc_at k t₂ ∧ lc_at k t₃

/--
A term is locally closed if and only if it is closed at level 0.

The concluded lemma is named `lc_from_lc_at` in the paper.  But for technical
reasons, we have to prove two directions separately to make the terminatation
checker happy.  Therefore, I have to adopt less confusing names for them.

- lc_to_lc_at
- lc_at_to_lc
- lc_iff_lc_at

The proof of this lemma involves termination issue, see ch. 3.8 Proofs.
-/
lemma lc_rec_open_var_rec : -- Lemma for proving lc_from_lc_at on abs case
  ∀ L : Finset ℕ, (∀ x ∉ L, lc_at k (var_opening k x t)) → lc_at (k + 1) t := by
  sorry

lemma lc_at_open_var_rec :
  lc_at (k + 1) t → lc_at k (var_opening k x t) := by
  sorry

lemma lc_to_lc_at : lc t → lc_at 0 t := by
  intro h
  induction h with
  | var => simp
  | app _ _ ih₁ ih₂ =>
    unfold lc_at
    exact ⟨ih₁, ih₂⟩
  | abs _ _ ih =>
    unfold lc_at
    apply lc_rec_open_var_rec
    exact ih
  | T => trivial
  | F => trivial
  | ite _ _ _ ih₁ ih₂ ih₃ =>
    unfold lc_at
    exact ⟨ih₁, ih₂, ih₃⟩

lemma lc_at_to_lc : lc_at 0 t → lc t := by
  intro h
  induction t with
  | fvar => apply lc.var
  | bvar => contradiction
  | app t₁ t₂ ih₁ ih₂ =>
    apply lc.app
    unfold lc_at at h
    · exact (ih₁ h.left)
    · exact (ih₂ h.right)
  | T => apply lc.T
  | F => apply lc.F
  | abs _ t ih =>
    apply lc.abs (L := ∅)
    intro x
    simp [v_open₀]
    suffices g : lc_at 0 (var_opening 0 x t) by
      -- apply lc_at_to_lc at g
      -- exact g
      sorry
    apply lc_at_open_var_rec
    rw [lc_at] at h
    exact h
  | ite _ _ _ ih₁ ih₂ ih₃ =>
    unfold lc_at at h
    let ⟨h₁, h₂, h₃⟩ := h
    apply lc.ite
    · exact (ih₁ h₁)
    · exact (ih₂ h₂)
    · exact (ih₃ h₃)

lemma lc_iff_lc_at : lc t ↔ lc_at 0 t := by
  exact ⟨lc_to_lc_at, lc_at_to_lc⟩


/--
Body of a Locally Closed Abstraction

Equivalent to the premise of the LC-ABS rule.
-/
@[simp] def body (t : Tm) : Prop := ∃ L : Finset ℕ, ∀ x ∉ L, lc (v_open₀ x t)

/--
An abstraction is locally closed if and only if its body satisfies the predicate
`body`.
-/
lemma lc_abs_iff_body : lc (.abs τ t) ↔ body t := by
  apply Iff.intro
  · intro h
    cases h
    next L _ =>
      exists L
  · rintro ⟨L, h⟩
    exact (.abs L h)

/--
If `t` is a body, then `t` opened with variable `x` is locally closed.
If `t` is locally closed, then the closing of `t` with respect to a variable `x`
yields a valid body.
-/
lemma open_var_lc : body t → lc (v_open₀ x t) := sorry
lemma close_var_lc : lc t → body (v_close₀ x t) := sorry


/-! # Free Variables

- 3.5 Free Variables and Substitution
-/

/--
Free Variables (ch. 3.5)

     fv (bvar i) ≡ ∅
     fv (fvar x) ≡ {x}
  fv (app t₁ t₂) ≡ fv (t₁) ∪ fv (t₂)
      fv (abs t) ≡ fv (t)
-/
@[simp]
def fv : Tm → Finset ℕ
  | .bvar _ => ∅
  | .fvar x => {x}
  | .app t₁ t₂ => (fv t₁) ∪ (fv t₂)
  | .abs _ t => fv t
  | T | F => ∅
  | .ite t₁ t₂ t₃ => (fv t₁) ∪ (fv t₂) ∪ (fv t₃)

@[simp] def fresh_in (x : ℕ) (t : Tm) : Prop := x ∉ fv t
infix:65 " # " => fresh_in

@[simp] def closed (t : Tm) : Prop := fv t = ∅

lemma open_var_fv : fv (v_open₀ x t) ⊆ fv t ∪ {x} := by
  sorry

lemma close_var_fv : fv (v_close₀ x t) = fv t \ {x} := by
  rw [v_close₀]
  generalize 0 = k
  induction t generalizing k with
  | T | F | bvar => simp
  | fvar y =>
    simp
    split_ifs with h
    · simp [h]
    · have : x ∉ ({y} : Finset ℕ) := by
        simp
        assumption
      exact (Finset.sdiff_eq_self_iff_disjoint.mpr
              (Finset.disjoint_singleton_right.mpr this)).symm
  | abs _ b ih =>
    simp
    exact ih (k + 1)
  | app _ _ ih₁ ih₂
  | ite _ _ _ ih₁ ih₂ ih₃ =>
    have ih₁' := ih₁ k
    have ih₂' := ih₂ k
    try have ih₃' := ih₃ k
    simp
    first | rw [ih₁', ih₂', ih₃']
          | rw [ih₁', ih₂']
    ext z
    simp
    tauto

lemma subst_body : body t ∧ lc u → body (subst u x t) := sorry

lemma pick_fresh (L : Finset ℕ) : ∃ x, x ∉ L := by
  exact Finset.exists_notMem L

noncomputable
def pick_fresh_class (L : Finset ℕ) : {x // x ∉ L} := by
  have h := pick_fresh L
  exact ⟨Classical.choose h, Classical.choose_spec h⟩

def pick_fresh_constr (L : Finset ℕ) : {x // x ∉ L} := by
  have h_ex := pick_fresh L
  have x := Nat.findX h_ex
  exact ⟨x.1, x.2.1⟩

/--
Substitution for a fresh name behaves as the identity function. (p. 10)
-/
lemma subst_fresh : x # t → subst u x t = t := by
  induction t <;> simp_all

/--
Round-Trip Lemmas of Variable Opening/Closing (ch. 3.2)

    ∖ˣ(tˣ) = t when x # t
    (∖ˣt)ˣ = t when lc t
-/
lemma close_open_var : x # t → v_close₀ x (v_open₀ x t) = t := by
  -- We need a stronger IH for the abs case, so generalize it from 0 to ∀ k : ℕ.
  unfold v_close₀ v_open₀
  generalize 0 = k
  induction t generalizing k with
  | T | F | fvar | app | abs | ite => simp_all
  | bvar i =>
    intro k; simp
    split <;> simp_all

lemma open_close_var : lc t → v_open₀ x (v_close₀ x t) = t := by
  intro h_lc
  unfold v_close₀ v_open₀
  generalize 0 = k
  induction h_lc generalizing k with
  | T | F => simp
  | var =>
    intros
    unfold var_closing
    split_ifs <;> simp_all
  | abs L h_lc ih =>
    simp_all
    sorry
  | _ => sorry
  -- Maybe not induction on term.
  -- induction t with
  -- | T | F => simp
  -- | fvar =>
  --   intros; simp
  --   split <;> simp_all
  -- | bvar i =>
  --   intros; simp
  --   contradiction
  -- | abs _ b ih =>
  --   sorry
  -- | _ => sorry


/-! # β-reduction

- 3.6 β-reduction and Opening
- 3.7 Connections Between Substitution and Opening
-/

/--
Opening (β-reduction)

Substitute the k-th unbound de Bruijn index with term `u` in the term `t`.
If `t` is the body of a locally-closed lambda, then the special case `open₀`
substitutes the term `u` for the occurrences of the outermost bound variable
in `t`.

               app (abs t) u ⟶_β tᵘ

open₀:
                   tᵘ ≡ {0 → u} t

opening k:
     {k → u} (bvar i) ≡ if (i = k) then u else (bvar i)
     {k → u} (fvar y) ≡ fvar y
  {k → u} (app t₁ t₂) ≡ app ({k → u} t₁) ({k → u} t₂)
      {k → u} (abs t) ≡ abs ({(k + 1) → u} t)

Variable opening can be recovered as a particular instance of opening:

  tˣ ≡ tᵘ  where u = fvar x
-/
@[simp]
def opening (k : ℕ) (u : Tm) : Tm → Tm
  | .bvar i => if i = k then u else bvar i
  | .fvar y => .fvar y
  | .app t₁ t₂ => .app (opening k u t₁) (opening k u t₂)
  | .abs τ t' => .abs τ (opening (k + 1) u t')
  | T => T
  | F => F
  | .ite t₁ t₂ t₃ => .ite (opening k u t₁)
                          (opening k u t₂)
                          (opening k u t₃)
@[simp] def open₀ := opening 0

/--
In the Rocq artifact, the author exploited the fact (see `opening`) that

  tˣ ≡ tᵘ  where u = fvar x

and defined variable opening as a special case of opening.  This makes some
proofs easier, and is inherited in Elif's implementation as well.

Here, since we respect the original definition in the paper when defining
variable opening, we have to prove this lemma manually.
-/
lemma var_opening_eq_opening : var_opening k x t = opening k (.fvar x) t := by
  induction t generalizing k with
  | _ => simp_all

lemma subst_intro : x # t → open₀ u t = subst u x (v_open₀ x t) := by
  intro hx_fresh_t
  rw [open₀, v_open₀]
  generalize 0 = k
  induction t generalizing k with
  | T | F => trivial
  | bvar =>
    rw [opening, var_opening]
    split_ifs <;> simp
  | fvar =>
    rw [opening, var_opening, subst]
    simp at hx_fresh_t ⊢
    intro
    contradiction
  | abs _ b ih =>
    rw [opening, var_opening, subst]
    simp
    exact ih hx_fresh_t (k + 1)
  | app _ _ ih₁ ih₂ =>
    rw [opening, var_opening, subst]
    simp at hx_fresh_t ⊢
    constructor
    · exact ih₁ hx_fresh_t.1 k
    · exact ih₂ hx_fresh_t.2 k
  | ite _ _ _ ih₁ ih₂ ih₃ =>
    rw [opening, var_opening, subst]
    simp at hx_fresh_t ⊢
    refine ⟨?_, ?_, ?_⟩
    · exact ih₁ hx_fresh_t.1 k
    · exact ih₂ hx_fresh_t.2.1 k
    · exact ih₃ hx_fresh_t.2.2 k

/--
Auxiliary lemma for proving `open_rec_lc`.

The Rocq aritifact proved the following:
  i ≠ j ∧ {i → u} ({j → v} t) = {j → v} t ⇒ ({i → u} t) = t

But the paper used this form (which is actually wrong):
  i ≠ j ∧ {i → u} ({j → v} t) = {i → u} t ⇒ ({i → u} t) = t
-/
lemma open_rec_lc_ind : i ≠ j →
  opening i u (opening j v t) = opening j v t  → opening i u t = t := by
    -- Need stronger IH for the abs case.
    induction t generalizing i j with
    | T | F | fvar => simp
    | bvar _ =>
      intro _ h_eq
      simp only [opening, ite_eq_right_iff] at h_eq ⊢
      split_ifs at h_eq <;> try intros; simp_all
    | abs _ b ih =>
      simp
      intro h_nq h_eq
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
Auxiliary lemma for proving `subst_open`, asserting that substitution for a
de Bruijn index does not affect a locally closed term. (ch. 3.8)
-/
lemma open_rec_lc : lc u → ∀ k, opening k v u = u := by
  intro h_lc
  induction h_lc with
  | T | F | var | app | ite => simp_all
  | abs _ _ ih =>
    intro k
    rename_i t' _ L _
    simp [opening]
    obtain ⟨x, hx⟩ := Finset.exists_notMem L
    apply open_rec_lc_ind (j := 0) (v := (.fvar x))
    · apply Nat.succ_ne_zero
    · rw [v_open₀] at ih
      simp only [var_opening_eq_opening] at ih
      exact ih x hx (k + 1)

/--
Substitution distributes over opening. (p. 12)

  [u/x](tᵛ) ≡ ([u/x]t)^([u/x]v)
-/
lemma subst_open :
  lc u → [u//x](open₀ v t) = open₀ [u//x](v) [u//x](t) := by
  unfold open₀
  generalize 0 = k
  induction t generalizing k with
  | T | F | app | ite | abs => simp_all
  | bvar i => simp; intros; split <;> simp
  | fvar y =>
    simp only [subst, opening]
    split
    · intro h_lc
      rw [open_rec_lc h_lc k]
    · simp


lemma close_var_rename :
  y # t → v_close₀ x t = v_close₀ y (subst (.fvar y) x t) := sorry
lemma subst_as_close_open :
  subst u x t = open₀ u (v_close₀ x t) := sorry

lemma subst_close_var : x ≠ y ∧ y # u →
  subst u x (v_close₀ y t) = v_close₀ y (subst u x t) := sorry

lemma subst_open_var : x ≠ y ∧ lc u →
  subst u x (v_open₀ y t) = v_open₀ y (subst u x t) := by
  intro ⟨h_neq, h_lc_u⟩
  rw [v_open₀]
  simp [var_opening_eq_opening]
  rw [←open₀]
  rw [subst_open h_lc_u (t := t) (v := .fvar y) (x := x)]
  simp [h_neq]

lemma subst_lc : lc t ∧ lc u → lc [u//x](t) := by
  intro ⟨h_lc_t, h_lc_u⟩
  induction h_lc_t with
  | T | F =>
    rw [subst]
    first | exact lc.T | exact lc.F
  | var =>
    rw [subst]
    split_ifs
    · assumption
    · exact lc.var
  | abs L h ih =>
    rw [subst]
    apply lc.abs (L := {x} ∪ L)
    intro y hy
    have ⟨hy_notin_x, hy_notin_L⟩ := Finset.notMem_union.mp hy
    rw [Finset.mem_singleton] at hy_notin_x
    rw [←subst_open_var ⟨Ne.symm hy_notin_x, h_lc_u⟩]
    exact ih y hy_notin_L
  | app _ _ ih₁ ih₂
  | ite _ _ _ ih₁ ih₂ ih₃ =>
    rw [subst]
    first | exact lc.ite ih₁ ih₂ ih₃
          | exact lc.app ih₁ ih₂

lemma open_lc : body t ∧ lc u → lc (open₀ u t) := by
  intro ⟨h_body_t, h_lc_u⟩
  rw [body] at h_body_t
  have ⟨L, h_L⟩ := h_body_t
  have ⟨x, hx⟩ := pick_fresh (L ∪ fv t)
  have hx_and := Finset.notMem_union.mp hx
  have := subst_intro (u := u) hx_and.2
  rw [this]
  apply subst_lc
  constructor
  · exact h_L x hx_and.1
  · assumption

end Tm
