import FlatParameters.ShortEdgesFrame

/-! A compatibility at the corner gives a path over the order
proof. Apply the dependent gluing theorem to the pointwise identity
family of two candidate triangles. -/

namespace RSTT.FlatParameters.Derivation.ShortEdges
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

namespace Frame
variable (d : Frame)
def paths (t u : Form) := lam d.source fun z => eq (app (d.uncurry t) z) (app (d.uncurry u) z)
def compareAt (t u l r : Form) :=
  Relative.atCorner d.b d.e d.m d.v d.w d.r
    (Relative.curryD d.i d.m (d.paths t u)) l r
def boundaryOf (a t u : Form) := d.boundary a (d.first u) (d.last u) (d.corner u) t
def equalityOnHorn (t u : Form) :=
  Relative.onHorn d.i d.b d.e d.m (d.paths t u)
end Frame

def twoTriangles (k : Disjunction.Binder) (body : Frame → Form → Form → Form → Form) :=
  setup k fun d => k (arr d.i (U 0)) fun a =>
  k (d.triangles a) fun t => k (d.triangles a) (body d a t)

def overOrder := lam Relative.fromSquareType fun op =>
  twoTriangles lam fun d a t u =>
  lam (d.boundaryOf a t u) fun z =>
    let r := six op (Horn.ord d.m d.b d.e) (app a d.e)
      (two t d.e d.b) (two u d.e d.b) (app d.v d.e) (app (fst z) d.e)
    four r (app d.w d.b) d.compare (app (fst (snd z)) d.b) (snd (snd z))

def overType := twoTriangles all fun d a t u =>
  all (d.boundaryOf a t u) fun z => d.compareAt t u (fst z) (fst (snd z))
theorem overChecked : Every .empty (overOrder 0) (arr Relative.fromSquareType overType 0) :=
  validate (by unfold accepts; decide +kernel)
def overOp := app overOrder Relative.fromSquare
theorem overReady : Every .empty (overOp 0) (overType 0) :=
  overChecked.app Relative.fromSquareChecked

def onHorn := lam overType fun c => lam Relative.patchType fun k =>
  twoTriangles lam fun d a t u =>
  lam (d.boundaryOf a t u) fun z =>
    let path := four (applyFrame c d) a t u z
    fst (four (applyFrame k d) (d.paths t u) (fst z) (fst (snd z)) path)
def onHornType := twoTriangles all fun d a t u =>
  arr (d.boundaryOf a t u) (d.equalityOnHorn t u)
def onHornArgs := arr overType (arr Relative.patchType onHornType)
theorem onHornChecked : Every .empty (onHorn 0) (onHornArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def patchOp := evaluate (onHorn 0) (overOp 0) Relative.patchOp
theorem patchTyped (Γ : Env) : Judges Γ patchOp (onHornType 0) := by
  have k : Judges Γ (onHorn 0) (onHornArgs 0) := onHornChecked.closed 0 Γ
  have e : Judges Γ (overOp 0) (overType 0) := overReady.closed 0 Γ
  exact (k.app e).app (Relative.patchTyped Γ)

end RSTT.FlatParameters.Derivation.ShortEdges
