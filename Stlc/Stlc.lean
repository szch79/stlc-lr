import Lean
import Mathlib.Tactic

open Lean Elab Command Term Meta

/-! # STLC -/

inductive Ty : Type where
  | bool
  | arr (τ₁ : Ty) (τ₂ : Ty)
deriving Repr, BEq, DecidableEq

inductive Tm : Type where
  | bvar (i : ℕ)
  | fvar (x : ℕ)
  | abs (τ : Ty) (t : Tm)
  | app (t₁ : Tm) (t₂ : Tm)
  | T
  | F
  | ite (t₁ : Tm) (t₂ : Tm) (t₃ : Tm)
deriving Repr, BEq


/-! # Substitution -/

/--
  Substitution

  [x → u] (bvar i) ≡ bvar i
  [x → u] (fvar y) ≡ if (x = y) then u else (fvar y)
  [x → u] (app t1 t2) ≡ app ([x → u]t1) ([x → u]t2)
  [x → u] (abs t) ≡ abs([x → u]t)
-/
@[simp]
def Tm.subst (u : Tm) (x : ℕ) : Tm → Tm
  | .bvar i => .bvar i
  | .fvar y => if x = y then u else (.fvar y)
  | .app t₁ t₂ => .app (subst u x t₁) (subst u x t₂)
  | .abs τ t => .abs τ (subst u x t)
  | .T => .T
  | .F => .F
  | .ite t₁ t₂ t₃ => .ite (subst u x t₁)
                          (subst u x t₂)
                          (subst u x t₃)

notation "[" u "//" x "](" t ")" => Tm.subst u x t

@[simp]
def Tm.size : Tm → ℕ
  | .T | .F | .bvar _ | .fvar _ => 1
  | .app t₁ t₂ => 1 + size t₁ + size t₂
  | .abs _ t => 1 + size t
  | .ite t₁ t₂ t₃ => 1 + size t₁ + size t₂ + size t₃


/-! # STLC DSL -/

declare_syntax_cat stlc_type
syntax:0 "Bool" : stlc_type
syntax:50 stlc_type " → " stlc_type : stlc_type
syntax:99 "(" stlc_type ")" : stlc_type

declare_syntax_cat stlc_term
syntax:0 "true" : stlc_term
syntax:0 "false" : stlc_term
syntax:1 "$" num : stlc_term
syntax:1 "#" num : stlc_term
syntax:9 "[" stlc_term "/" num "]" stlc_term : stlc_term
syntax:10 stlc_term stlc_term : stlc_term
syntax:80 "λ" stlc_type ". " stlc_term : stlc_term
syntax:90 "if " stlc_term " then " stlc_term " else" stlc_term : stlc_term
syntax:99 "(" stlc_term ")" : stlc_term

partial def elab_stlc_type : Syntax → MetaM Expr
  | `(stlc_type| Bool) => return mkConst ``Ty.bool
  | `(stlc_type| $τ₁:stlc_type → $τ₂:stlc_type) => do
    let τ₁ ← elab_stlc_type τ₁
    let τ₂ ← elab_stlc_type τ₂
    mkAppM ``Ty.arr #[τ₁, τ₂]
  | `(stlc_type| ( $τ:stlc_type )) => elab_stlc_type τ
  | _ => throwUnsupportedSyntax

partial def elab_stlc_term : Syntax → MetaM Expr
  | `(stlc_term| true) => return mkConst ``Tm.T
  | `(stlc_term| false) => return mkConst ``Tm.F
  | `(stlc_term| $ $id:num) => do
    mkAppM ``Tm.bvar #[mkNatLit id.getNat]
  | `(stlc_term| # $id:num) =>
    mkAppM ``Tm.fvar #[mkNatLit id.getNat]
  | `(stlc_term| [ $u:stlc_term / $x:num ] $t:stlc_term) => do
    let u ← elab_stlc_term u
    let t ← elab_stlc_term t
    mkAppM ``Tm.subst #[u, mkNatLit x.getNat, t]
  | `(stlc_term| $t₁:stlc_term $t₂:stlc_term) => do
    let t₁ ← elab_stlc_term t₁
    let t₂ ← elab_stlc_term t₂
    mkAppM ``Tm.app #[t₁, t₂]
  | `(stlc_term| λ $τ:stlc_type . $t:stlc_term) => do
    let τ ← elab_stlc_type τ
    let t ← elab_stlc_term t
    mkAppM ``Tm.abs #[τ, t]
  | `(stlc_term| if $t₁:stlc_term then $t₂:stlc_term else $t₃:stlc_term) => do
    let t₁ ← elab_stlc_term t₁
    let t₂ ← elab_stlc_term t₂
    let t₃ ← elab_stlc_term t₃
    mkAppM ``Tm.ite #[t₁, t₂, t₃]
  | `(stlc_term| ( $t:stlc_term )) => elab_stlc_term t
  | _ => throwUnsupportedSyntax

elab " ⟪ " t:stlc_term " ⟫ " : term => elab_stlc_term t


/-! # Tests -/

#check ⟪ (λ Bool. if $1 then #1 else false) true ⟫
#check ⟪ [true / 1] λ Bool. #1 ⟫

example : ⟪ [true / 1] λ Bool. #1 ⟫ = ⟪ λ Bool . ([true / 1] (#1)) ⟫ := by
  rw [←Tm.subst]

example : ⟪ [#2 / 1] λ Bool. $0 #1 ⟫ = ⟪ λ Bool. $0 #2 ⟫ := by
  simp
