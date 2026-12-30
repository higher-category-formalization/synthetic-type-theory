import FlatParameters.EdgeSquareApplication

/-! Specialize the inner test to the restriction of the chosen square, and Theorem 26 to its bottom edge. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition
open TT TT.Form TT.Induction Disjunction
open MarkDistribution (mark)
open RelativeGluing (arrow rows slice orth atMaps ortho)
set_option maxRecDepth 28000
set_option maxHeartbeats 7600000

namespace ViaSquare
open Promotion.Squares (X A Q Y V context)
open Outer (onShape square botOf)
set_option pp.maxSteps 650
def surface := Outer.square ShortEdges.actual Y 6
def scene (Γ : Env) (n : Nat) := (context Γ n).bind surface
def probe := onShape ShortEdges.actual Promotion.Squares.Q
def d := onShape ShortEdges.actual Y
def iTest := orth TT.horn TT.simplex TT.incl d 7
def profile := Expr.two .app Triangle.hornTest (after Triangle.shape (A 7) (probe 7))
def filler := app V probe 7
def subst : Sub := Transpose.add (Transpose.add (fun _ => .univ 0) (Y 7)) (.var 0)
variable (Γ : Env) (n : Nat)
theorem family : Judges (scene Γ n) (Y 7) Outer.B := (Promotion.Squares.yTyped Γ n).wk surface
theorem surfaceTyped : Judges (context Γ n) surface (.univ 0) := by
  have u := Promotion.Squares.yTyped Γ n
  exact .pi (.basic .interval) (.pi (.basic .interval)
    ((((u.wk (I 0)).wk (I 0)).app (Judges.here.wk _)).app .here))
theorem drawn : Judges (scene Γ n) (.var 0) (Outer.square ShortEdges.actual Y 7) :=
  Judges.here (a:=surface)
theorem assigned : SubOK (Outer.env .empty) (scene Γ n) subst := by
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact drawn Γ n)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact family Γ n)
  intro k a ρ z
  cases z.1
theorem iTestSort : Judges (scene Γ n) iTest (.univ 0) :=
  (Outer.hornsSort .empty).replace (assigned Γ n)
theorem probeTyped : Judges (scene Γ n) (probe 7) (Triangle.shape.fn (X 7)) := by
  have t := Judges.here (Γ:=scene Γ n) (a:=Triangle.shape)
  have v := ((Promotion.Squares.atPlane Γ n).wk surface).wk Triangle.shape
  exact .lam (Triangle.shapeTyped _) ((v.app t.fst).app t.snd.fst)
theorem profileBeta : Conv profile iTest := by
  refine Conv.trans (y:=app RelativeGluing.edgeTest d 7) (.two RelativeGluing.onHorn.symm ?_) .beta
  exact .bind (.refl _) (.trans (.two (.refl _) .beta)
    (.symm (.trans (.two .beta (.refl _)) .beta)))
theorem fillerTyped : Judges (scene Γ n) filler iTest := by
  have x : Judges (scene Γ n) filler profile :=
    ((Promotion.Squares.atInner Γ n).wk surface).app (probeTyped Γ n)
  exact x.conv (iTestSort Γ n) profileBeta
def edgeInput := app (Promotion.Extension.Q Y) (botOf (free 6)) 7
def edgeOutput := Promotion.FixedHorn.cocartAt I lo Promotion.meet Promotion.low Promotion.same
  Promotion.uniq Y (botOf (free 6)) 7
def promoted := Expr.two .app (Promotion.Squares.overEdge.wk 0) (botOf (free 6) 7)
theorem promotedTyped : Judges (scene Γ n) promoted (edgeInput.fn edgeOutput) := by
  have e : Judges (scene Γ n) (botOf (free 6) 7) (Promotion.Extension.sideType I lo Y 7) :=
    (Outer.Cocart.edgeReady .empty).replace (assigned Γ n)
  exact ((Promotion.Squares.overEdgeTyped Γ n).wk surface).app e
end ViaSquare

end RSTT.FlatParameters.Derivation.EdgeComposition
