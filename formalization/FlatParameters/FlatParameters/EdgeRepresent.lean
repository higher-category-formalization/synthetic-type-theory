import FlatParameters.EdgeArrows

/-! Read a marked section of a square as a curried triangle with pointwise identifications along the bottom. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition
open TT TT.Form TT.Induction Disjunction
open MarkDistribution (mark)
open RelativeGluing (arrow rows slice orth atMaps ortho)
set_option maxRecDepth 28000
set_option maxHeartbeats 7600000

namespace Outer
open ShortEdges (Frame applyFrame)
open Promotion

open Matching (model self fam sec maps values base zero)
open ShortEdges (actual)
def bottomRule (d : Frame) := all (arr d.source (U 0)) fun h =>
  isEquiv (Matching.markedAt d h) (Matching.markedSide d h) (Matching.run d h)
def bottomOp := Matching.inFrame Matching.sideOp
theorem bottomTyped (Γ : Env) : Judges Γ bottomOp (bottomRule actual 0) := by
  have k := Matching.sideTyped Γ
  exact (((((((k.app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app
    (.basic .meet)).app (.basic .intervalSet)).app (.basic .botLe)).app (.basic .leTop)).app
    (.basic .orderUnique)

def chart (d : Frame) (a : Form) := inCoordinates d.i d.m (onShape d a)
def labels (d : Frame) (a x : Form) := lam d.source fun z =>
  lam (app (onShape d a) z) fun y => arr (zero d z) (eq y (app (onShape d x) z))
def equivalent (d : Frame) (x t : Form) :=
  lam d.source fun z => eq (app t z) (app (onShape d x) z)
def markFamily (d : Frame) (a x : Form) :=
  lam (chart d a) fun t => Relative.links d.i (d.first t) (edge d x)
def compareMarks (d : Frame) (a x : Form) :=
  lam (maps d.source (onShape d a)) fun t => Matching.run d (equivalent d x t)
def curried (d : Frame) (a : Form) := inMap d.i d.m (onShape d a)
def rawAnswer (d : Frame) (a x : Form) :=
  let y := onShape d a
  let b := chart d a
  let c := labels d a x
  let g := markFamily d a x
  isEquiv (Matching.members d.source y c) (Matching.sigma b g)
    (Matching.take d.source y c b g (curried d a) (compareMarks d a x))
def representBody (d : Frame) (a x : Form) := lam Matching.readGoal fun convert =>
  lam (bottomRule d) fun use => lam curryRule fun cur =>
    let y := onShape d a
    let ready := lam (maps d.source y) fun t => app use (equivalent d x t)
    let collect := six convert d.source y (labels d a x) (chart d a) (markFamily d a x) (curried d a)
    three collect (compareMarks d a x) (three cur d.i d.m y) ready
def representArgs (d : Frame) (a x : Form) :=
  arr Matching.readGoal (arr (bottomRule d) (arr curryRule (rawAnswer d a x)))
theorem representChecked (Γ : Env) :
    Judges (env Γ) (representBody actual A X 2) (representArgs actual A X 2) :=
  checkedHere (x:=representBody model fam sec 8)
    (t:=representArgs model fam sec 8) Γ (by unfold valid; decide +kernel)
def representOp := Expr.two .app (evaluate (representBody actual A X 2) Matching.readOp bottomOp)
  Promotion.Rho.Actual.coordsProof
theorem rawTyped (Γ : Env) : Judges (env Γ) representOp (rawAnswer actual A X 2) :=
  (((representChecked Γ).app (Matching.readTyped (env Γ))).app (bottomTyped (env Γ))).app
    (curryTyped (env Γ))
theorem representBeta : Conv (rawAnswer actual A X 2) (invertible Y H v) :=
  ((conversion _ _ 90).get (by decide +kernel)).down
theorem representTyped (Γ : Env) : Judges (env Γ) representOp (invertible Y H v) :=
  (rawTyped Γ).conv (invertibleTyped (ySort Γ) (hSort Γ) (vTyped Γ)) representBeta

end Outer

end RSTT.FlatParameters.Derivation.EdgeComposition
