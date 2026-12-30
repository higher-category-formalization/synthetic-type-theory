import FlatParameters.VertexAlgebra

namespace RSTT.FlatParameters.Derivation.Promotion.Vertices
open TT TT.Form TT.Induction Disjunction Horn Geometry Relative
set_option maxRecDepth 32000
set_option maxHeartbeats 6200000

def projection (left : Bool) (a u : Form) :=
  lam a fun i => lam a fun j => app u (if left then i else j)
def stable (a b k z : Form) :=
  all a fun y => eq (two k y z) (two k b z)
def compareValue (u k z b i j p : Form) :=
  meetPaths (app u z) (two k i z) (two k j z) (two k b z) (app p i) (app p j)
def cornerPath (u k z b e p : Form) := compareValue u k z b b e p

def halves (bind : Disjunction.Binder)
    (k : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form →
      Form → Form → Form) :=
  frame bind fun a b e m s => bind (reflexive a m) fun t => bind (arr a (U 0)) fun u =>
  bind (inside a b e m (projection true a u)) fun l =>
  bind (inside a b e m (projection false a u)) fun r =>
  bind (Diagonal.square a u) fun f =>
  bind (stable a b f b) fun p =>
  bind (stable a b f e) (k a b e m s t u l r f p)
def beginAt (a b f : Form) := lam a fun i => lam a fun _ => two f b i
def rightAt (a e f : Form) := lam a fun _ => lam a fun j => two f e j
def turned (a f : Form) := lam a fun i => lam a fun j => two f j i
def fixed (a i f : Form) := lam a fun j => refl (two f i j)
def arriving (a u b e f p : Form) := lam a fun i => compareValue u f b b i e p
def leaving (a u b e f q : Form) := lam a fun j => compareValue u f e b b j q

def startHalf :=
  lam gridResult fun v => lam samePathType fun c =>
  halves lam fun a b e m s t u l _ f _ q =>
    let j := four c (app u e) (two f b e) (two f b e) (app q b)
    app (six (six v a b e m s t) (projection true a u) l (beginAt a b f)
      (turned a f) (fixed a b f) (leaving a u b e f q)) j
def endHalf :=
  lam gridResult fun v => lam samePathType fun c =>
  halves lam fun a b e m s t u _ r f p _ =>
    let j := four c (app u b) (two f e b) (two f b b) (app p e)
    let h := back 0 (eq (two f e b) (two f e b))
      (compareValue u f b b e e p) (refl (two f e b)) j
    app (six (six v a b e m s t) (projection false a u) r f
      (rightAt a e f) (arriving a u b e f p) (fixed a e f)) h
def startSpec := halves all fun a b e _ _ _ u _ _ f _ q =>
  endpoints a b e (beginAt a b f) (turned a f) (fixed a b f) (leaving a u b e f q)
def endSpec := halves all fun a b e _ _ _ u _ _ f p _ =>
  endpoints a b e f (rightAt a e f) (arriving a u b e f p) (fixed a e f)
def startHalfType := arr gridResult (arr samePathType startSpec)
def endHalfType := arr gridResult (arr samePathType endSpec)
theorem startHalfChecked : Every .empty (startHalf 0) (startHalfType 0) :=
  validate (by unfold accepts; decide +kernel)

theorem endHalfChecked : Every .empty (endHalf 0) (endHalfType 0) :=
  validate (by unfold accepts; decide +kernel)

def firstHalf := evaluate (startHalf 0) compareGrid (samePath 0)
def lastHalf := evaluate (endHalf 0) compareGrid (samePath 0)
theorem firstTyped (Γ : Env) : Judges Γ firstHalf (startSpec 0) := by
  have v : Judges Γ (startHalf 0) (startHalfType 0) := startHalfChecked.closed 0 Γ
  exact (v.app (compareGridTyped Γ)).app (samePathChecked.closed 0 Γ)
theorem lastTyped (Γ : Env) : Judges Γ lastHalf (endSpec 0) := by
  have v : Judges Γ (endHalf 0) (endHalfType 0) := endHalfChecked.closed 0 Γ
  exact (v.app (compareGridTyped Γ)).app (samePathChecked.closed 0 Γ)

end RSTT.FlatParameters.Derivation.Promotion.Vertices
