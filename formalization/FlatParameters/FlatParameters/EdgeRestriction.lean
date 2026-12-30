import FlatParameters.EdgeRetractions

/-! Restriction of the mark along an endomap of a proposition
acts by the identity. Use this computation also when both index
and bound witness vary. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition
open TT TT.Form TT.Induction Disjunction
open MarkDistribution (mark)
open RelativeGluing (arrow rows slice orth atMaps ortho)
set_option maxRecDepth 28000
set_option maxHeartbeats 7600000

def weaken (w a x m h : Form) := pair (mark w a x) (fst m)
  (lam w fun i => app (snd m) (app h i))
def weakenRule := all (U 0) fun w => arr (mere w)
  (all (U 0) fun a => all a fun x => all (mark w a x) fun m =>
    all (arr w w) fun h => eq (weaken w a x m h) m)
def weakenBody := lam GluingHorn.fe fun ext => lam Probes.Comparison.etaType fun rep =>
  lam (U 0) fun w => lam (mere w) fun irr => lam (U 0) fun a =>
  lam a fun x => lam (mark w a x) fun m => lam (arr w w) fun h =>
    let t := eq (fst m) x
    let c := mark w a x
    let p := five ext w (const w t) (lam w fun i => app (snd m) (app h i)) (snd m)
      (lam w fun i => ap (snd m) (two irr (app h i) i))
    let q := ap (lam (arr w t) (pair c (fst m))) p
    let k := three rep a (lam a fun y => arr w (eq y x)) m
    chain 0 c (weaken w a x m h) (pair c (fst m) (snd m)) m q k
def weakenArgs := arr GluingHorn.fe (arr Probes.Comparison.etaType weakenRule)
theorem weakenChecked : Every .empty (weakenBody 0) (weakenArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def weakenOp := evaluate (weakenBody 0) extProof.read Probes.Comparison.etaTerm.read
theorem weakenReady : Every .empty weakenOp (weakenRule 0) :=
  (weakenChecked.app GluingHorn.feTyped).app Probes.Comparison.etaTyped

def partialMarks (i w v a x : Form) := all i fun j => arr (app v j) (mark (app w j) a x)
def varying (k : Disjunction.Binder) (body : Form → Form → Form → Form → Form →
    Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun i => k (arrow i) fun w => k (arrow i) fun v =>
  k (U 0) fun a => k a fun x => k (partialMarks i w v a x) fun f =>
  k i fun j => k (app v j) fun p => k (mere (app w j)) fun u =>
    k (mere (app v j)) (body i w v a x f j p u)
def comparison (w v a x f j p l : Form) :=
  all (app v l) fun q => all (arr (app w j) (app w l)) fun g =>
    eq (weaken (app w j) a x (two f l q) g) (two f j p)
def comparisonRule := varying all fun i w v a x f j p _ _ =>
  all i fun l => arr (eq j l) (comparison w v a x f j p l)
def comparisonBody := lam weakenRule fun wk =>
  varying lam fun i w v a x f j p u s =>
  lam i fun l => lam (eq j l) fun e =>
    let r := lam i fun z => comparison w v a x f j p z
    let d := lam (app v j) fun q => lam (arr (app w j) (app w j)) fun g =>
      let m := two f j q
      let v₁ := six wk (app w j) u a x m g
      let v₂ := ap (app f j) (two s q p)
      chain 0 (mark (app w j) a x) (weaken (app w j) a x m g) m (two f j p) v₁ v₂
    carry 0 i r j d l e

theorem comparisonChecked : Every .empty (comparisonBody 0) (arr weakenRule comparisonRule 0) :=
  validate (by unfold accepts; decide +kernel)
def comparisonOp := Expr.two .app (comparisonBody 0) weakenOp
theorem comparisonReady : Every .empty comparisonOp (comparisonRule 0) :=
  comparisonChecked.app weakenReady

end RSTT.FlatParameters.Derivation.EdgeComposition
