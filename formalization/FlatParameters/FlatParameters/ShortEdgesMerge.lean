import FlatParameters.ShortEdgesCone

/-! After extending over the simplex, the value no longer
depends on a proof of the disjunction. Recover both legs and the
square using the two injections. -/

namespace RSTT.FlatParameters.Derivation.ShortEdges
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

namespace Frame
variable (d : Frame)
def allCones (a f g h t : Form) := all d.i fun i => all d.i fun j =>
  all (Horn.ord d.m j i) fun u => d.cone a f g h i j (three t i j u)
def meeting (a f g h : Form) := Form.sum (d.triangles a) (d.allCones a f g h)
end Frame

def erase := lam Seam.mergeType fun k =>
  setupEdges lam fun d a f g h =>
    lam (d.withProof a f g h) fun z =>
      let t := d.curry (fst z)
      let v := lam d.i fun i => lam d.i fun j => lam (Horn.ord d.m j i) fun u =>
        let r := six k (eq i d.e) (eq j d.b) (app a i) (d.upper a g i j)
          (d.bottom a f i j) (two h i j)
        two r (three t i j u) (app (snd z) (Horn.atPoint d.i d.m i j u))
      pair (d.meeting a f g h) t v

def eraseType := setupEdges all fun d a f g h =>
  arr (d.withProof a f g h) (d.meeting a f g h)
theorem eraseChecked : Every .empty (erase 0) (arr Seam.mergeType eraseType 0) :=
  validate (by unfold accepts; decide +kernel)

def eraseOp := Expr.two .app (erase 0) Seam.mergeOp
theorem eraseTyped (Γ : Env) : Judges Γ eraseOp (eraseType 0) := by
  have k : Judges Γ (erase 0) (arr Seam.mergeType eraseType 0) := eraseChecked.closed 0 Γ
  exact k.app (Seam.mergeTyped Γ)

def joined := lam dataType fun p => lam liftType fun q => lam eraseType fun r =>
  setupEdges lam fun d a f g h => lam (d.inner a) fun e =>
    let run := fun x => four (applyFrame x d) a f g h
    app (run r) (two (run q) e (run p))
def joinedType := setupEdges all fun d a f g h => arr (d.inner a) (d.meeting a f g h)
def joinedInputs := arr dataType (arr liftType (arr eraseType joinedType))
theorem joinedChecked : Every .empty (joined 0) (joinedInputs 0) :=
  validate (by unfold accepts; decide +kernel)

def joinedOp := Expr.two .app (evaluate (joined 0) dataOp (liftOp 0)) eraseOp
theorem joinedTyped (Γ : Env) : Judges Γ joinedOp (joinedType 0) := by
  have k : Judges Γ (joined 0) (joinedInputs 0) := joinedChecked.closed 0 Γ
  have z : Judges Γ (liftOp 0) (liftType 0) := liftReady.closed 0 Γ
  exact ((k.app (dataTyped Γ)).app z).app (eraseTyped Γ)

end RSTT.FlatParameters.Derivation.ShortEdges
