import FlatParameters.ShortEdgesFrame
import FlatParameters.ShortEta

/-! The corner square and the two edge homotopies determine
an equality in the dependent sum. Its third coordinate retains the
matching path. -/

namespace RSTT.FlatParameters.Derivation.ShortEdges
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

def packEquality := lam ShortSeam.goal fun decide =>
  cases lam fun d a f g p =>
  lam (d.triangles a) fun t => lam (d.boundary a f g p t) fun z =>
    let k := six decide d.i d.b d.e a (d.first t) f
    app (six k (d.last t) g (d.corner t) p (fst z) (fst (snd z))) (snd (snd z))

def packType := cases all fun d a f g p =>
  all (d.triangles a) fun t => arr (d.boundary a f g p t)
    (eq (app (d.project a) t) (d.pack a f g p))
theorem packChecked : Every .empty (packEquality 0) (arr ShortSeam.goal packType 0) :=
  validate (by unfold accepts; decide +kernel)
def packOp := Expr.two .app (packEquality 0) ShortSeam.term
theorem packTyped (Γ : Env) : Judges Γ packOp (packType 0) := by
  have k : Judges Γ (packEquality 0) (arr ShortSeam.goal packType 0) := packChecked.closed 0 Γ
  exact k.app (ShortSeam.typed Γ)

namespace Frame
variable (d : Frame)
def preimage (a z : Form) := d.lifted a (fst z) (fst (snd z)) (snd (snd z))
def selection (a : Form) := all (d.rim a) (d.preimage a)
def unmap (a k : Form) := lam (d.rim a) fun z => fst (app k z)
def right (a k : Form) := all (d.rim a) fun z => eq (app (d.project a) (app (d.unmap a k) z)) z
def left (a k : Form) := all (d.triangles a) fun t => eq (app (d.unmap a k) (app (d.project a) t)) t
end Frame

def rightTerm := lam packType fun pairEq => lam ShortSeam.etaGoal fun eta =>
  setup lam fun d => lam (arr d.i (U 0)) fun a => lam (d.selection a) fun k =>
    lam (d.rim a) fun z =>
      let u := fst z
      let v := fst (snd z)
      let p := snd (snd z)
      let x := app k z
      let l := six (applyFrame pairEq d) a u v p (fst x) (snd x)
      let r := five eta d.i d.b d.e a z
      chain 0 (d.rim a) (app (d.project a) (fst x)) (d.pack a u v p) z l r
def rightType := setup all fun d => all (arr d.i (U 0)) fun a =>
  all (d.selection a) (d.right a)
def rightArgs := arr packType (arr ShortSeam.etaGoal rightType)
theorem rightChecked : Every .empty (rightTerm 0) (rightArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def rightOp := evaluate (rightTerm 0) packOp ShortSeam.etaOp
theorem rightTyped (Γ : Env) : Judges Γ rightOp (rightType 0) := by
  have k : Judges Γ (rightTerm 0) (rightArgs 0) := rightChecked.closed 0 Γ
  exact (k.app (packTyped Γ)).app (ShortSeam.etaTyped Γ)

end RSTT.FlatParameters.Derivation.ShortEdges
