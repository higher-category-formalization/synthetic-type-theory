import FlatParameters.RelativeReflect

namespace RSTT.FlatParameters.Derivation.Relative.Shift
open TT TT.Form TT.Induction Disjunction Horn Lattice
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

def onSegment :=
  lam reflectType fun f => lam raisedType fun k =>
  riseArgs lam fun a b e m s v w r d n u high t seg h i alpha =>
    let supply := fun z => five (six (six z a b e m s v) w r d n u high) t seg h i alpha
    app (supply f) (supply k)

def segmentType := riseArgs all fun a _ e m _ _ w _ d n _ _ _ _ h i _ =>
  abovePath a e m w d n h i

def segmentInputs := arr reflectType (arr raisedType segmentType)

theorem segmentChecked : Every .empty (onSegment 0) (segmentInputs 0) :=
  validate (by unfold accepts; decide +kernel)

def segmentOp := evaluate (onSegment 0) reflected raised
theorem segmentTyped (Γ : Env) : Judges Γ segmentOp (segmentType 0) := by
  have f : Judges Γ (onSegment 0) (segmentInputs 0) := segmentChecked.closed 0 Γ
  have g : Judges Γ reflected (reflectType 0) := reflectedReady.closed 0 Γ
  exact (f.app g).app (raisedTyped Γ)

def atParameter :=
  lam segmentType fun f =>
  frameArgs lam fun a b e m s v w r d n =>
  lam (above a m n) fun u => lam (topJoin a e n) fun high => lam (reflexive a n) fun same =>
  lam (U 0) fun t => lam (condition a b e m t) fun seg =>
  lam (arr (tri a m) t) fun h => lam a fun i => lam (tail a e n (lower a b m v) h i) fun alpha =>
    let k := five (six (six f a b e m s v) w r d n u high) t seg h i alpha
    two k i (app same i)

def atType := frameArgs all fun a b e m _ v w _ d n =>
  arr (above a m n) (arr (topJoin a e n) (arr (reflexive a n)
  (all (U 0) fun t => arr (condition a b e m t)
    (all (arr (tri a m) t) fun h => all a fun i =>
    arr (tail a e n (lower a b m v) h i)
      (eq (app h (app (thin a m d) i)) (app h (app (upper a e m w) i)))))))

theorem parameterChecked : Every .empty (atParameter 0) (arr segmentType atType 0) :=
  validate (by unfold accepts; decide +kernel)

def pointOp := Expr.two .app (atParameter 0) segmentOp
theorem pointTyped (Γ : Env) : Judges Γ pointOp (atType 0) := by
  have f : Judges Γ (atParameter 0) (arr segmentType atType 0) := parameterChecked.closed 0 Γ
  exact f.app (segmentTyped Γ)

def specialize (f : Expr) := evaluate (Lattice.base f) aboveOp joinH
def point := Expr.two .app (specialize pointOp) selfJoin
def segment := specialize segmentOp

def pointStatement :=
  all (U 0) fun t => arr (TT.segal t)
  (all (arr TT.simplex t) fun h => all Form.I fun i =>
    arr (tail Form.I Form.hi Lattice.join TT.edge01 h i)
      (eq (app h (app TT.diagonal i)) (app h (app TT.edge12 i))))

def segmentStatement :=
  all (U 0) fun t => arr (TT.segal t)
  (all (arr TT.simplex t) fun h => all Form.I fun i =>
    arr (tail Form.I Form.hi Lattice.join TT.edge01 h i)
      (all Form.I fun j => arr (eq (two Lattice.join j i) j)
        (eq (app h (app TT.diagonal j)) (app h (app TT.edge12 j)))))

theorem pointResult (Γ : Env) : Judges Γ point (pointStatement 0) := by
  have h := ((((((((pointTyped Γ).app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app
    (.basic .meet)).app (.basic .intervalSet)).app (.basic .botLe)).app (.basic .leTop)).app
    (.basic .orderUnique)
  exact ((((h.app (.basic .leSelf)).app (.basic .join)).app (aboveTyped Γ)).app (joinHTyped Γ)).app
    (selfJoinTyped Γ)

theorem segmentResult (Γ : Env) : Judges Γ segment (segmentStatement 0) := by
  have h := ((((((((segmentTyped Γ).app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app
    (.basic .meet)).app (.basic .intervalSet)).app (.basic .botLe)).app (.basic .leTop)).app
    (.basic .orderUnique)
  exact (((h.app (.basic .leSelf)).app (.basic .join)).app (aboveTyped Γ)).app (joinHTyped Γ)

end RSTT.FlatParameters.Derivation.Relative.Shift
