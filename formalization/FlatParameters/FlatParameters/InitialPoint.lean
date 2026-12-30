import FlatParameters.RezkEvaluation
import FlatParameters.WalkingNullity

/-! Combine the Rezk closure result with the three pushouts, keeping
the starting equality as a field throughout. -/
namespace RSTT.FlatParameters.Pointed
open TT Derivation
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000

open Form
def p := free 0
def x := free 2
def edge := LocalSelection.edge
def evidence := given p 1
def index := app p lo 2
def space := LocalSelection.pointed p x 3

def context (Γ : Env) := ((Γ.bind edge).bind evidence).bind index

def atZero := Expr.two .app (evaluate result (.var 2) (.var 1)) (.basic .lo)
def fixed := Expr.two .app atZero (.var 0)
def compare := evaluate Push.walkingMap space fixed

theorem typeAt (Γ : Env) : Judges (context Γ) space (.univ 0) :=
  ofOld (g:=[index,evidence,edge]) (TT.checked 60 rfl)
    (Extends.bind (Extends.bind (Extends.bind Extends.empty _) _) _)

theorem started (Γ : Env) : Judges (context Γ) fixed (TT.rezk (LocalSelection.pointed p x) 3) := by
  have a := ((Judges.here (Γ:=Γ) (a:=edge)).wk evidence).wk index
  have z := (Judges.here (Γ:=Γ.bind edge) (a:=evidence)).wk index
  have w := Judges.here (Γ:=(Γ.bind edge).bind evidence) (a:=index)
  have k := (rezk (context Γ)).app a
  exact ((k.app z).app (.basic .lo)).app w

theorem comparison (Γ : Env) :
    Judges (context Γ) compare (Push.diagrams (LocalSelection.pointed p x) 3) :=
  ((Push.walkingNullity _).app (typeAt Γ)).app (started Γ)


def quantify (t : Expr) := Expr.bind .lam edge (.bind .lam evidence (.bind .lam index t))
def diagramTest := all (pow (U 0)) fun a =>
  arr (given a) (all (app a lo) fun b => Push.diagrams (LocalSelection.pointed a b))

theorem evidenceTyped (Γ : Env) : Judges (Γ.bind edge) evidence (.univ 0) :=
  ofOld (g:=[edge]) (TT.checked 115 rfl) (Extends.empty.bind _)

theorem indexTyped (Γ : Env) : Judges ((Γ.bind edge).bind evidence) index (.univ 0) :=
  (LocalSelection.baseTyped Γ).wk evidence

theorem atStart (Γ : Env) : Judges Γ (quantify fixed) (initial 0) :=
  .lam (LocalSelection.edgeTyped Γ) (.lam (evidenceTyped Γ) (.lam (indexTyped Γ) (started Γ)))

theorem diagrams (Γ : Env) : Judges Γ (quantify compare) (diagramTest 0) :=
  .lam (LocalSelection.edgeTyped Γ) (.lam (evidenceTyped Γ) (.lam (indexTyped Γ) (comparison Γ)))

end RSTT.FlatParameters.Pointed
