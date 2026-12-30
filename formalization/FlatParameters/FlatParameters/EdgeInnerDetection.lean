import FlatParameters.EdgeInnerGeometry

/-! Equality of sections over the right face is detected on its standard interval parametrization. -/

namespace RSTT.FlatParameters.Derivation.EdgeComposition.Side
open TT TT.Form TT.Induction Disjunction
open ShortEdges (Frame setup applyFrame)
open GluingHorn (total rim orthogonal restr flatAt cutAt predProp simpleOn)
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

open Matching (separation)
def marked (d : Frame) := rim d.source (predicate d)
def rows (d : Frame) (p : Form) := all d.i fun i => app p (side d i)
def evalSide (d : Frame) (p : Form) := lam (marked d p) fun f =>
  lam d.i fun i => app f (inclusion d i)

def inputs (k : Disjunction.Binder) (body : Frame → Form → Form → Form) :=
  setup k fun d => k (straight d) fun s => k (arr d.source (U 0)) (body d s)
def separated := inputs all fun d _ p => separation (marked d p) (evalSide d p)
def seeTerm := lam GluingHorn.fe fun ext => lam Relative.identifyType fun see =>
  lam GluingHorn.pairRule fun elim =>
  inputs lam fun d s p =>
    let r := evalSide d p
    let x := marked d p
    let b := face d
    let evaluateAt := fun f z => lam (atEnd d z) fun v => app f (pair b z v)
    lam x fun f => lam x fun g => lam (eq (app r f) (app r g)) fun e =>
      let m := lam d.source fun z => all (atEnd d z) fun v =>
        eq (app f (pair b z v)) (app g (pair b z v))
      let l := lam d.i fun j => app p (side d j)
      let v := lam d.i fun i =>
        let t := side d i
        let q := eq d.e d.e
        let j := two (Relative.pointwise d.i l (app r f) (app r g)) e i
        let k := app (six see q (two d.s d.e d.e) (const q (app p t)) (refl d.e) (evaluateAt f t) (evaluateAt g t)) j
        app (Relative.pointwise q (const q (app p t)) (evaluateAt f t) (evaluateAt g t)) k
      let c := lam d.source fun z => lam (atEnd d z) fun q =>
        let w := carry 0 d.source m (side d (fst (snd z))) (app v (fst (snd z))) z (two s z q)
        app (app (lam (app m z) id) w) q
      let pathOver := lam b fun z => eq (app f z) (app g z)
      let allPaths := four elim d.source (predicate d) pathOver c
      five ext b (lam b fun z => app p (fst z)) f g allPaths
def seeArgs := arr GluingHorn.fe (arr Relative.identifyType (arr GluingHorn.pairRule separated))
theorem seeChecked : Every .empty (seeTerm 0) (seeArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def seeOp := Expr.two .app (evaluate (seeTerm 0) extProof.read Relative.identifyOp)
  GluingHorn.pairElim.read
theorem seeReady : Every .empty seeOp (separated 0) :=
  ((seeChecked.app GluingHorn.feTyped).app Relative.identifyReady).app GluingHorn.pairChecked

end RSTT.FlatParameters.Derivation.EdgeComposition.Side
