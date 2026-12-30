import FlatParameters.DiagonalCutGeometry

/-! Apply local bounds in the first coordinate. Its zero face lies on the diagonal. -/

namespace RSTT.FlatParameters.Derivation.DiagonalCut
open TT TT.Form TT.Induction Disjunction
open ShortEdges (Frame setup applyFrame)
open GluingHorn (total rim orthogonal restr flatAt cutAt predProp simpleOn)
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

open GluingHorn (bottom boundType symmetric zero)
open GluingHorn.LocalCut (rule endpoints bounds condition)
def first (d : Frame) := lam d.source fst
def atFirst (d : Frame) (k : Form) := lam d.source fun z => app k (fst z)
def zeroFace (d : Frame) := bottom d.source (predicate d) d.b (first d)
def lowTerm := lam boundType fun bound =>
  setup lam fun d => lam (symmetric d.i d.m) fun c =>
    lam d.source fun z => lam (eq (fst z) d.b) fun p =>
      let k := five bound d.i d.b d.m d.v c
      let y := fst (snd z)
      let x := fst z
      let l := four k y x (snd (snd z)) p
      chain 0 d.i y d.b x l (back 0 d.i x d.b p)
def lowType := setup all fun d => arr (symmetric d.i d.m) (zeroFace d)
theorem lowChecked : Every .empty (lowTerm 0) (arr boundType lowType 0) :=
  validate (by unfold accepts; decide +kernel)
def lowOp := app lowTerm GluingHorn.bound
theorem lowReady : Every .empty (lowOp 0) (lowType 0) :=
  lowChecked.app GluingHorn.boundChecked

def estimate (d : Frame) (k : Form) :=
  bounds d.source d.m (app k d.e) (first d) (atFirst d k)
def estimateType := setup all fun d => arr (endpoints d.i d.e d.m)
  (all (arr d.i d.i) fun k => condition d.source d.i d.m (estimate d k))
def estimateTerm := setup lam fun d => lam (endpoints d.i d.e d.m) fun u =>
  lam (arr d.i d.i) fun k => lam (arr d.source (U 0)) fun p =>
  lam (simpleOn d.source d.i d.m p) fun s => lam d.source fun z =>
    four u k (fst z) (app p z) (app s z)
theorem estimateChecked : Every .empty (estimateTerm 0) (estimateType 0) :=
  validate (by unfold accepts; decide +kernel)

def covered (d : Frame) := orthogonal d.source (predicate d)
def adapted (d : Frame) (k p : Form) := cutAt d.source (zero d.source d.b (atFirst d k)) p
def denseFace := setup all fun d => arr (symmetric d.i d.m) (arr (endpoints d.i d.e d.m)
  (all (arr d.i d.i) fun k => all (arr d.source (U 0)) fun p =>
    arr (simpleOn d.source d.i d.m p) (arr (covered d p) (covered d (adapted d k p)))))
def denseTerm := lam rule fun cut => lam lowType fun low => lam estimateType fun estimateAt =>
  setup lam fun d => lam (symmetric d.i d.m) fun c => lam (endpoints d.i d.e d.m) fun u =>
  lam (arr d.i d.i) fun k =>
    let a := six cut d.i d.b d.m d.v c d.source
    let b := five a (predicate d) (app k d.e) (first d) (atFirst d k) (app (applyFrame low d) c)
    let prop := lam d.source fun z => two d.s (fst (snd z)) (fst z)
    three b d.s prop (two (applyFrame estimateAt d) u k)
def denseArgs := arr rule (arr lowType (arr estimateType denseFace))
theorem denseChecked : Every .empty (denseTerm 0) (denseArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def denseOp := Expr.two .app (evaluate (denseTerm 0) GluingHorn.LocalCut.estimates (lowOp 0)) (estimateTerm 0)
theorem denseTyped (Γ : Env) : Judges Γ denseOp (denseFace 0) := by
  have k : Judges Γ (denseTerm 0) (denseArgs 0) := denseChecked.closed 0 Γ
  have l : Judges Γ (lowOp 0) (lowType 0) := lowReady.closed 0 Γ
  have e : Judges Γ (estimateTerm 0) (estimateType 0) := estimateChecked.closed 0 Γ
  exact ((k.app (GluingHorn.LocalCut.typed Γ)).app l).app e

end RSTT.FlatParameters.Derivation.DiagonalCut
