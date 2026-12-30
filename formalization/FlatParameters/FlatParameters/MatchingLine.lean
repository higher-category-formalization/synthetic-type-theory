import FlatParameters.MatchingAction
import FlatParameters.MatchingEncode
import FlatParameters.FixedTest

/-! Maps on the actual interval in a context containing a small line and a section. -/

namespace RSTT.FlatParameters.Derivation.Matching
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

open ShortEdges (Frame actual setup applyFrame)
open FixedEdge (A Y)
def env := FixedEdge.line
def D := FixedEdge.domain
def W := FixedEdge.codomain
def X := sectionsOf actual A Y 2
def Z := alongLine actual A Y 2
def B := tagged actual A Y 2
def u := mark actual A Y 2
def v := taggedMap actual A Y 2
def w := pointedMap actual A Y 2
def r := restrict actual (constant .leSelf) A Y 2
def p := FixedEdge.forget A Y 2
def q := readAt actual (constant .leSelf) A Y 2

theorem aVar (Γ : Env) : Judges (env Γ) (.var 1) LocalSelection.edge :=
  (Judges.here (Γ:=Γ) (a:=LocalSelection.edge)).wk (LocalSelection.sections 1)
theorem fVar (Γ : Env) : Judges (env Γ) (.var 0) (LocalSelection.sections 2) := .here
theorem xTyped (Γ : Env) : Judges (env Γ) X (.univ 0) :=
  ofOld (g:=[LocalSelection.sections 1,LocalSelection.edge]) (TT.checked 90 (by decide +kernel))
    (Extends.bind (Extends.empty.bind _) _)
theorem zTyped (Γ : Env) : Judges (env Γ) Z (.univ 0) :=
  ofOld (g:=[LocalSelection.sections 1,LocalSelection.edge]) (TT.checked 90 (by decide +kernel))
    (Extends.bind (Extends.empty.bind _) _)
theorem bTyped (Γ : Env) : Judges (env Γ) B (.univ 0) :=
  ofOld (g:=[LocalSelection.sections 1,LocalSelection.edge]) (TT.checked 90 (by decide +kernel))
    (Extends.bind (Extends.empty.bind _) _)

def inFrame (x : Expr) := Expr.two .app (Horn.shapeArgs x) (.basic .orderUnique)
def inLine (x : Expr) := Expr.two .app (inFrame x) (.basic .leSelf)
def withAF (x : Expr) := evaluate x (.var 1) (.var 0)

def commutes (a l m f g : Expr) := Expr.bind .pi a
  (.two .ident (.two .app (g.wk 0) (.two .app (l.wk 0) (.var 0)))
    (.two .app (m.wk 0) (.two .app (f.wk 0) (.var 0))))

theorem commutesSort {Γ : Env} {a b c d l m f g : Expr}
    (ha : Judges Γ a (.univ 0)) (hd : Judges Γ d (.univ 0))
    (hl : Judges Γ l (a.fn b)) (hm : Judges Γ m (c.fn d))
    (hf : Judges Γ f (a.fn c)) (hg : Judges Γ g (b.fn d)) :
    Judges Γ (commutes a l m f g) (.univ 0) :=
  .pi ha (.ident (hd.wk a)
    ((hg.wkFn a).applyFn ((hl.wkFn a).applyFn .here))
    ((hm.wkFn a).applyFn ((hf.wkFn a).applyFn .here)))

end RSTT.FlatParameters.Derivation.Matching
