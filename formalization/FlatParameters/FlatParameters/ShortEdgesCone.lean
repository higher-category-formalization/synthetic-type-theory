import FlatParameters.ShortEdgesOverlap

/-! Form a pointwise cone and transport it through the given
dependent inner-horn equivalence. This step still remembers the
particular proof of the disjunction. -/

namespace RSTT.FlatParameters.Derivation.ShortEdges
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

def setupEdges (k : Disjunction.Binder)
    (body : Frame → Form → Form → Form → Form → Form) :=
  setup k fun d => k (arr d.i (U 0)) fun a => k (d.sectionOf a) fun f =>
    k (d.outgoing a) fun g => k (d.overlap a f g) (body d a f g)

namespace Frame
variable (d : Frame)

def cone (a f g h i j z : Form) := Seam.cone (eq i d.e) (eq j d.b) (app a i)
    (d.upper a g i j) (d.bottom a f i j) (two h i j) z
def data (a f g h : Form) :=
  all d.i fun i => all d.i fun j => arr (Relative.cut d.b d.e i j)
    (Form.sum (app a i) (d.cone a f g h i j))
def overRes (a f g h k : Form) :=
  all d.source fun u => all (Relative.innerAt d.b d.e u) fun w =>
    d.cone a f g h (fst u) (fst (snd u)) (app k (pair d.horn u w))
def withProof (a f g h : Form) :=
  Form.sum (d.full a) fun t => all d.source fun u => arr (Relative.innerAt d.b d.e u)
    (d.cone a f g h (fst u) (fst (snd u)) (app t u))

end Frame

def dataTerm := lam Seam.logical fun op =>
  setupEdges lam fun d a f g h =>
    lam d.i fun i => lam d.i fun j => lam (Relative.cut d.b d.e i j) fun w =>
      let k := five op (eq i d.e) (eq j d.b) (two d.s i d.e) (two d.s j d.b) w
      four k (app a i) (d.upper a g i j) (d.bottom a f i j) (two h i j)
def dataType := setupEdges all fun d a f g h => d.data a f g h
theorem dataChecked : Every .empty (dataTerm 0) (arr Seam.logical dataType 0) :=
  validate (by unfold accepts; decide +kernel)
def dataOp := Expr.two .app (dataTerm 0) Seam.operation
theorem dataTyped (Γ : Env) : Judges Γ dataOp (dataType 0) := by
  have k : Judges Γ (dataTerm 0) (arr Seam.logical dataType 0) := dataChecked.closed 0 Γ
  exact k.app (Seam.operationTyped Γ)

def lifting := lam Seam.alongType fun op =>
  setupEdges lam fun d a f g h =>
    lam (d.inner a) fun e => lam (d.data a f g h) fun w =>
      let val := fun u => two w (fst u) (fst (snd u))
      let k := lam d.horn fun z => fst (app (val (fst z)) (snd z))
      let mat := lam (d.partialSection a) (d.overRes a f g h)
      let s := lam d.source fun u => lam (Relative.innerAt d.b d.e u) fun v => snd (app (val u) v)
      two (five op (d.full a) (d.partialSection a) (d.res a) e mat) k s
def liftType := setupEdges all fun d a f g h =>
  arr (d.inner a) (arr (d.data a f g h) (d.withProof a f g h))
theorem liftChecked : Every .empty (lifting 0) (arr Seam.alongType liftType 0) :=
  validate (by unfold accepts; decide +kernel)

def liftOp := app lifting Seam.alongEquiv
theorem liftReady : Every .empty (liftOp 0) (liftType 0) :=
  liftChecked.app Seam.alongChecked

end RSTT.FlatParameters.Derivation.ShortEdges
