import FlatParameters.EdgeFirst

/-! Open a square of small types and a section. Reuse the interval context of the matching argument. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition
open TT TT.Form TT.Induction Disjunction
open MarkDistribution (mark)
open RelativeGluing (arrow rows slice orth atMaps ortho)
set_option maxRecDepth 28000
set_option maxHeartbeats 7600000

namespace Outer
open ShortEdges (Frame applyFrame)
open Promotion

open ShortEdges (actual)
open Matching (model fam sec self setupScope substLine)
def A := free 0
def X := free 1
def B := Geometry.domain I 0
def F := square actual A 1
def env (Γ : Env) := (Γ.bind B).bind F
def D := side actual A X 2
def W := pointed actual A X 2
def p := readFixed Matching.transportBody actual same A X 2
def H := tagged actual A X 2
def Y := terms actual A X 2
def Z := along actual A X 2
def u := fromPath actual A X 2
def v := includeMark actual A X 2
def w := pointMap actual A X 2
def j := delta actual same A X 2
def q := readAt Matching.transportBody actual same A X 2
def boundary := FixedHorn.cocartAt I lo Promotion.meet low same uniq A (edge actual X) 2

theorem aVar (Γ : Env) : Judges (env Γ) (.var 1) B :=
  (Judges.here (Γ:=Γ) (a:=B)).wk F
theorem xVar (Γ : Env) : Judges (env Γ) (.var 0) (square actual A 2) := .here

def scope : Scope :=
  (setupScope.bind (Geometry.domain model.i 6)).bind (square model fam 7)
def valid (x t : Expr) := (check (colimits 130) scope (embed x) t).isSome
theorem checkedHere {x t : Expr} (Γ : Env) (h : valid x t) :
    Judges (env Γ) (sub substLine (shift 0 x)) (sub substLine (shift 0 t)) := by
  have o := ((check (colimits 130) scope (embed x) t).get h).down
  rw [raw_embed] at o
  have e : Rises 0 scope.env scope.env := by
    intro i ρ a g
    have : ∀ z, shift 0 z = z := by
      intro z
      induction z <;> simp [shift, *]
      cases ‹Binary› <;> simp [opAt]
    rw [this]
    exact g
  have b : SubOK scope.env (env Γ) substLine :=
    SubOK.under (μ:=.plain) (b:=square model fam 7)
      (SubOK.under (μ:=.plain) (b:=Geometry.domain model.i 6) (Matching.fits Γ))
  exact (o e).replace b

theorem dTyped (Γ : Env) : Judges (env Γ) D (.univ 0) :=
  checkedHere (x:=side model fam sec 8) (t:=.univ 0) Γ (by unfold valid; decide +kernel)
theorem wSort (Γ : Env) : Judges (env Γ) W (.univ 0) :=
  checkedHere (x:=pointed model fam sec 8) (t:=.univ 0) Γ (by unfold valid; decide +kernel)

end Outer

end RSTT.FlatParameters.Derivation.EdgeComposition
