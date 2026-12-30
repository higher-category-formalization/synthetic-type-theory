import FlatParameters.MarkedAssembly
import FlatParameters.DiagonalCut
import FlatParameters.MatchingDiagonal

/-! Instantiate the relative closure properties at the actual
diagonal and the simpliciality predicate. -/
namespace RSTT.FlatParameters.Derivation.MarkedRows
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (rows arrow atMaps ortho)
open GluingHorn (simpleCode)
set_option maxRecDepth 36000
set_option maxHeartbeats 8600000

def test := ortho I TT.simplex TT.diagonal
def row := lam TT.simplex fst
def zero := lam TT.simplex fun z => eq (fst (snd z)) lo

open Matching (model self setupScope realize)
def validAt (x t : Expr) := (check (colimits 110) setupScope (embed x) t).isSome
theorem obtainAt {x t : Expr} (Γ : Env) (h : validAt x t) :
    Judges Γ (sub realize x) (sub realize t) := by
  have p := ((check (colimits 110) setupScope (embed x) t).get h).down
  rw [raw_embed] at p
  have e : Rises 0 setupScope.env setupScope.env := by
    intro i ρ a b
    rw [RelativeGluing.unshift]
    exact b
  have l := p e
  rw [RelativeGluing.unshift,RelativeGluing.unshift] at l
  exact l.replace (Matching.fits Γ)

def varTest := ortho model.i model.source (Horn.thin model.i model.m self)
theorem testTyped (Γ : Env) : Judges Γ (test 0) (predicate TT.simplex 0) :=
  obtainAt (x:=varTest 6) (t:=predicate model.source 6) Γ (by unfold validAt; decide +kernel)
theorem diagonalTyped (Γ : Env) : Judges Γ (TT.diagonal 0) (arr I TT.simplex 0) :=
  closed (TT.checked 140 (by decide +kernel)) Γ
theorem rowTyped (Γ : Env) : Judges Γ (row 0) (arr TT.simplex I 0) :=
  closed (TT.checked 140 (by decide +kernel)) Γ
theorem zeroTyped (Γ : Env) : Judges Γ (zero 0) (arrow TT.simplex 0) :=
  closed (TT.checked 140 (by decide +kernel)) Γ

def named (x : Expr) := Expr.two .app (evaluate x (I 0) (TT.simplex 0)) (TT.diagonal 0)
def loc := evaluate (pointBody 0) Categories.simplicial simpleOp
def useAt := evaluate (Expr.two .app (evaluate diagramOp (TT.simplex 0) (test 0)) Categories.simplicial)
  (named RelativeGluing.displayTotal) (named verticalOp)
def guidedOp := evaluate useAt (named gateAt) loc
theorem locTyped (Γ : Env) : Judges Γ loc (pointRule simpleCode 0) := by
  have h : Judges Γ (pointBody 0) (pointArgs 0) := pointChecked.closed 0 Γ
  exact (h.app (Categories.simplicialTyped Γ)).app (simpleTyped Γ)

theorem guidedTyped (Γ : Env) : Judges Γ guidedOp (guided TT.simplex test simpleCode 0) := by
  have i := Judges.basic (g:=Γ) .interval
  have t := Triangle.shapeTyped Γ
  have j := diagonalTyped Γ
  have a := (((RelativeGluing.sumAtTyped Γ).app i).app t).app j
  have b := (((verticalTyped Γ).app i).app t).app j
  have c := (((gateAtTyped Γ).app i).app t).app j
  have h := (((diagramTyped Γ).app t).app (testTyped Γ)).app (Categories.simplicialTyped Γ)
  exact (((h.app a).app b).app c).app (locTyped Γ)
end RSTT.FlatParameters.Derivation.MarkedRows
