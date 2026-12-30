import FlatParameters.RhoCodePreimage

/-! Instantiate the path action at the first edge and the base triangle. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Outer.Ordinary

namespace Seam

open Squares (X A stage)
open Pullback.Standard (frame res)
open Literal (H Δ)

namespace Reinsert
open Pullback.Standard (displayed displayedTotal forget forgetEdge)

namespace Apply
open Transpose (add)
open Pullback.Standard.Variables (checkAfter)
def b := free 0
def s := free 1
def t := free 2
def l := free 3
def d := free 4
def r := free 5
def e := free 6
def q := free 7
def i := free 8
def f := free 9
def u := free 10
def k := free 11
def x := free 12
def y := free 13
def a := free 14
def op := free 15
def pre := Action.preimage q d r i f
def applyOp := three (six (six op b s t l d r) e q i f u k) x y a
def answer (n : Nat) := Action.answer n s t l d r e q i f u k x y
def context (n : Nat) := ([
  Action.law n 0, eq x y 14, pre 13, pre 12, Action.firstEdge q i e u 11,
  l 10, t 9, arr q s 8, U n 7, arr s l 6, arr t b 5, arr s b 4, U n 3, U n 2, U n 1, U n 0] :
  List Expr).foldr (fun z val => Scope.bind val z) Scope.empty
def args (n : Nat) :=
  let vars := add (add (add (add (fun _ => .univ 0) (Pullback.Standard.base 6))
    (displayedTotal 6)) (Family.triangles 6)) (Family.arrows 6)
  let maps := add (add (add vars (forget 6)) (res 6)) (forgetEdge 6)
  let geom := add (add (add maps (c 6)) (values 6)) (triangle H 6)
  let fe := add (add geom (labeledPoint w 6)) (.two .app ((constant n).wk 0) (w 6))
  let both := add (add fe (elt (Joint.fromTotal n) 6)) (elt (Joint.fromSections n) 6)
  add (add both (elt (Joint.assembled n) 6)) (Action.act n 0)
variable (Γ : Env) (n : Nat)
theorem assignment (hn : n = 0 ∨ n = 1)
    (b₀ : Judges (stage Γ n) (Pullback.Standard.base 5) (.univ n))
    (p₀ : Judges (stage Γ n) (displayed 5) ((Pullback.Standard.base 5).fn (.univ 0)))
    (r₀ : Judges (stage Γ n) (res 5) (arr Family.triangles Pullback.Standard.base 5))
    (e₀ : Judges (stage Γ n) (forgetEdge 5) (arr displayedTotal Family.arrows 5))
    (h : Judges (stage Γ n) (horns 5) (.univ n))
    (v : Judges (Δ Γ n) (w 6) (horns 6))
    (q₀ : Judges (Δ Γ n) (c 6) (.univ n))
    (m : Judges (stage Γ n) (make 5) (makeType 5))
    (g : Judges (stage Γ n) (constant n) (all horns first 5))
    (x₀ : Judges (Δ Γ n) (elt (Joint.fromTotal n) 6) (packet 6))
    (y₀ : Judges (Δ Γ n) (elt (Joint.fromSections n) 6) (packet 6))
    (a₀ : Judges (Δ Γ n) (elt (Joint.assembled n) 6)
      (eq (elt (Joint.fromTotal n)) (elt (Joint.fromSections n)) 6))
    (z : Judges (Δ Γ n) (Action.act n 0) (Action.law n 0)) :
    SubOK (context n).env (Δ Γ n) (args n) := by
  let M := Literal.source 5
  have s₀ := (Display.totalTyped b₀ p₀).wk M
  simp only [Nat.max_zero] at s₀
  unfold context args
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by
    refine Literal.castType z ?_
    rcases hn with rfl|rfl <;> decide +kernel)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by
    refine Literal.castType a₀ ?_
    rcases hn with rfl|rfl <;> decide +kernel)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by
    refine Literal.castType y₀ ?_
    rcases hn with rfl|rfl <;> decide +kernel)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by
    refine Literal.castType x₀ ?_
    rcases hn with rfl|rfl <;> decide +kernel)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact (g.wk M).app v)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact ((labelTyped Γ n h).wk M).app v)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact projectedTyped Γ n)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact (m.wk M).app v)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact q₀)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact e₀.wk M)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact r₀.wk M)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact (Display.fstTyped b₀ p₀).wkFn M)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact (Family.arrowsTyped Γ n).wk M)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact (Triangular.inputTyped Γ n).wk M)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact s₀)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact b₀.wk M)
  intro j t ρ h
  cases h.1

def derive (n : Nat) := sub (args n) (applyOp 16)
def result (n : Nat) := sub (args n) (answer n 16)

theorem applyPath (hn : n = 0 ∨ n = 1) (ok : SubOK (context n).env (Δ Γ n) (args n)) :
    Judges (Δ Γ n) (derive n) (result n) :=
  checkAfter (u:=applyOp 16) (t:=answer n 16) (context n) ok (by rcases hn with rfl|rfl <;> decide +kernel)
theorem pathTyped0 : Judges (Δ Γ 0) (derive 0) (result 0) :=
  applyPath Γ 0 (.inl rfl) (assignment Γ 0 (.inl rfl) (Pullback.Standard.Variables.baseTyped0 Γ)
    (Pullback.Standard.Variables.displayTyped0 Γ) (Pullback.Standard.Variables.resTyped0 Γ)
    (Pullback.Standard.forgetEdgeTyped Γ 0 (Pullback.Standard.Variables.baseTyped0 Γ)
      (Pullback.Standard.Variables.displayTyped0 Γ) (Pullback.Standard.Variables.sectionTyped0 Γ))
    (hornsTyped0 Γ) (Open.boundaryTyped0 Γ) (At.cTyped0 Γ) (typed0 Γ) (constantTyped0 Γ)
    (leftTyped0 Γ) (rightTyped0 Γ) (At.action0 Γ) (Action.actChecked0.closed 0 _))
theorem pathTyped1 : Judges (Δ Γ 1) (derive 1) (result 1) :=
  applyPath Γ 1 (.inr rfl) (assignment Γ 1 (.inr rfl) (Pullback.Standard.Variables.baseTyped1 Γ)
    (Pullback.Standard.Variables.displayTyped1 Γ) (Pullback.Standard.Variables.resTyped1 Γ)
    (Pullback.Standard.forgetEdgeTyped Γ 1 (Pullback.Standard.Variables.baseTyped1 Γ)
      (Pullback.Standard.Variables.displayTyped1 Γ) (Pullback.Standard.Variables.sectionTyped1 Γ))
    (hornsTyped1 Γ) (Open.boundaryTyped1 Γ) (At.cTyped1 Γ) (typed1 Γ) (constantTyped1 Γ)
    (leftTyped1 Γ) (rightTyped1 Γ) (At.action1 Γ) (Action.actChecked1.closed 0 _))
end Apply
end Reinsert
end Seam
end Outer.Ordinary
end RSTT.FlatParameters.Derivation.Promotion.Rho
