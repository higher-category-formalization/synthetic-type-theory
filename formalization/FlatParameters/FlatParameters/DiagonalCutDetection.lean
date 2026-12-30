import FlatParameters.DiagonalCutGeometry

/-! Equality of sections over the equality face is detected on canonical diagonal points. -/

namespace RSTT.FlatParameters.Derivation.DiagonalCut
open TT TT.Form TT.Induction Disjunction
open ShortEdges (Frame setup applyFrame)
open GluingHorn (total rim orthogonal restr flatAt cutAt predProp simpleOn)
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

open Matching (separation)
def marked (d : Frame) := rim d.source (predicate d)
def rows (d : Frame) (h p : Form) := all d.i fun i => app p (diag d h i)
def evalDiag (d : Frame) (h p : Form) := lam (marked d p) fun f =>
  lam d.i fun i => app f (inclusion d h i)

def inputs (k : Disjunction.Binder) (body : Frame → Form → Form → Form → Form) :=
  params k fun d h => k (straight d h) fun s => k (arr d.source (U 0)) (body d h s)
def separated := inputs all fun d h _ p => separation (marked d p) (evalDiag d h p)
def seeTerm := lam GluingHorn.fe fun ext => lam Relative.identifyType fun see =>
  lam GluingHorn.pairRule fun elim =>
  inputs lam fun d h s p =>
    let r := evalDiag d h p
    let x := marked d p
    let b := face d
    let evaluateAt := fun f z => lam (eqCoords d z) fun v => app f (pair b z v)
    lam x fun f => lam x fun g => lam (eq (app r f) (app r g)) fun e =>
      let m := lam d.source fun z => all (eqCoords d z) fun v =>
        eq (app f (pair b z v)) (app g (pair b z v))
      let l := lam d.i fun j => app p (diag d h j)
      let v := lam d.i fun i =>
        let t := diag d h i
        let q := eq i i
        let j := two (Relative.pointwise d.i l (app r f) (app r g)) e i
        let k := app (six see q (two d.s i i) (const q (app p t)) (refl i) (evaluateAt f t) (evaluateAt g t)) j
        app (Relative.pointwise q (const q (app p t)) (evaluateAt f t) (evaluateAt g t)) k
      let c := lam d.source fun z => lam (eqCoords d z) fun q =>
        let w := carry 0 d.source m (diag d h (fst z)) (app v (fst z)) z (two s z q)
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

end RSTT.FlatParameters.Derivation.DiagonalCut
