import FlatParameters.MatchingInversion
import FlatParameters.PromotionTriangleExt

/-! Pass from sections on the nested sum to curried
triangles. Equality is checked after eliminating both pairs. -/

namespace RSTT.FlatParameters.Derivation.Matching
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

open ShortEdges (Frame setup applyFrame)
open Promotion.Interpolation (triangleExtType extReady extOp)
def curryMap (d : Frame) (a : Form) := lam (d.full a) d.curry

def seeTriangle := lam Relative.splitRule fun split => lam GluingHorn.fe fun ext =>
  setup lam fun d => lam (arr d.i (U 0)) fun a =>
  lam (d.full a) fun f => lam (d.full a) fun g =>
  lam (eq (app (curryMap d a) f) (app (curryMap d a) g)) fun p =>
    let m := lam d.source fun z => eq (app f z) (app g z)
    let q := lam d.i fun i => lam d.i fun j => lam (Horn.ord d.m j i) fun u =>
      ap (lam (d.triangles a) fun t => three t i j u) p
    five ext d.source (d.family a) f g (fst (four split d.i d.m m q))

def seeType := setup all fun d => all (arr d.i (U 0)) fun a =>
  separation (d.full a) (curryMap d a)
def seeArgs := arr Relative.splitRule (arr GluingHorn.fe seeType)
theorem seeChecked : Every .empty (seeTriangle 0) (seeArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def curryInject := evaluate (seeTriangle 0) Relative.splitScript.read extProof.read
theorem curryInjectReady : Every .empty curryInject (seeType 0) :=
  (seeChecked.app Relative.splitChecked).app GluingHorn.feTyped

def ontoTriangle := lam Relative.splitRule fun split => lam triangleExtType fun ext =>
  setup lam fun d => lam (arr d.i (U 0)) fun a => lam (d.triangles a) fun t =>
    let z := four split d.i d.m (d.family a) t
    let p := app (curryMap d a) (fst z)
    let k := lam d.i fun i => const d.i (app a i)
    let h := six ext d.i d.m k p t (snd z)
    pair (Form.fiber (d.full a) (curryMap d a) t) (fst z) h
def coverType := setup all fun d => all (arr d.i (U 0)) fun a =>
  covers (d.full a) (d.triangles a) (curryMap d a)
def coverArgs := arr Relative.splitRule (arr triangleExtType coverType)
theorem coverChecked : Every .empty (ontoTriangle 0) (coverArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def covered := evaluate (ontoTriangle 0) Relative.splitScript.read extOp
theorem coverReady : Every .empty covered (coverType 0) :=
  (coverChecked.app Relative.splitChecked).app extReady

def curryTerm := lam equivalence fun inv => lam seeType fun l => lam coverType fun r =>
  setup lam fun d => lam (arr d.i (U 0)) fun a =>
    five inv (d.full a) (d.triangles a) (curryMap d a)
      (app (applyFrame l d) a) (app (applyFrame r d) a)
def curryType := setup all fun d => all (arr d.i (U 0)) fun a =>
  isEquiv (d.full a) (d.triangles a) (curryMap d a)
def curryArgs := arr equivalence (arr seeType (arr coverType curryType))
theorem curryChecked : Every .empty (curryTerm 0) (curryArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def curryOp := Expr.two .app (evaluate (curryTerm 0) invOp curryInject) covered
theorem curryTyped (Γ : Env) : Judges Γ curryOp (curryType 0) := by
  have k : Judges Γ (curryTerm 0) (curryArgs 0) := curryChecked.closed 0 Γ
  have l : Judges Γ curryInject (seeType 0) := curryInjectReady.closed 0 Γ
  have r : Judges Γ covered (coverType 0) := coverReady.closed 0 Γ
  exact ((k.app (invTyped Γ)).app l).app r

end RSTT.FlatParameters.Derivation.Matching
