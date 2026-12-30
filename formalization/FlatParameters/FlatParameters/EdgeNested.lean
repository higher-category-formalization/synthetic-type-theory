import FlatParameters.EdgeMark

/-! For W → E with E a proposition, retract a mark at E from
an E-mark of a W-mark. The projection remembers the action on paths. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition
open TT TT.Form TT.Induction Disjunction
open MarkDistribution (mark)
open RelativeGluing (arrow rows slice orth atMaps ortho)
set_option maxRecDepth 28000
set_option maxHeartbeats 7600000

def retract (a b : Form) := Form.sum (arr a b) fun s =>
  Form.sum (arr b a) fun r => GluingHorn.triangles a r s
def nested (w e a x : Form) := mark e (mark w a x) (origin w a x)
def forget (w e a x : Form) := lam (nested w e a x) fun m =>
  pair (mark e a x) (fst (fst m)) (lam e fun i => ap (project w a x) (app (snd m) i))

def factors := all (U 0) fun w => all (U 0) fun e => arr (mere e) (arr (arr w e)
  (all (U 0) fun a => all a fun x => retract (mark e a x) (nested w e a x)))
def factorsBody := lam GluingHorn.fe fun ext =>
  lam Probes.Comparison.etaType fun rep => lam liftPath fun lift =>
  lam (U 0) fun w => lam (U 0) fun e => lam (mere e) fun irr => lam (arr w e) fun toE =>
  lam (U 0) fun a => lam a fun x =>
    let c := mark e a x
    let d := nested w e a x
    let h := fun m => lam w fun j => app (snd m) (app toE j)
    let steps := fun m i =>
      let k := lam w fun j => ap (snd m) (two irr i (app toE j))
      app (six lift w a (fst m) x (app (snd m) i) (h m)) k
    let l := lam c fun m =>
      let y := pair (mark w a x) (fst m) (h m)
      pair d y (lam e fun i => fst (steps m i))
    let r := forget w e a x
    let k := lam c fun m =>
      let tag := eq (fst m) x
      let p := five ext e (const e tag)
        (lam e fun i => ap (project w a x) (fst (steps m i))) (snd m)
        (lam e fun i => snd (steps m i))
      let v := ap (lam (arr e tag) (pair c (fst m))) p
      let z := three rep a (lam a fun y => arr e (eq y x)) m
      chain 0 c (app r (app l m)) (pair c (fst m) (snd m)) m v z
    pair (retract c d) l (pair (Form.sum (arr d c) fun q => GluingHorn.triangles c q l) r k)
def factorsArgs := arr GluingHorn.fe (arr Probes.Comparison.etaType (arr liftPath factors))
theorem factorsChecked : Every .empty (factorsBody 0) (factorsArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def factorsOp := Expr.two .app (evaluate (factorsBody 0) extProof.read
  Probes.Comparison.etaTerm.read) liftOp
theorem factorsReady : Every .empty factorsOp (factors 0) :=
  ((factorsChecked.app GluingHorn.feTyped).app Probes.Comparison.etaTyped).app liftReady

end RSTT.FlatParameters.Derivation.EdgeComposition
