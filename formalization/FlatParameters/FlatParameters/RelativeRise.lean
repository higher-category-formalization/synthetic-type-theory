import FlatParameters.RelativeInterval

namespace RSTT.FlatParameters.Derivation.Relative.Shift
open TT TT.Form TT.Induction Disjunction Horn Lattice
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

/-! Raise the first coordinate by a fixed i. The second coordinate
is still bounded by the first by meet absorption. -/

def move (a m n u i x y q : Form) :=
  Horn.atPoint a m (two n x i) y (four u x y i q)

def rise (a m n u h i : Form) :=
  lam (tri a m) fun z => app h (move a m n u i (fst z) (fst (snd z)) (snd (snd z)))

def vertical (a e m w h : Form) := compose a h (upper a e m w)
def tail (a e n k f i : Form) :=
  all a fun j => eq (app f (app k (two n j i))) (app f (app k e))

def riseArgs (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form →
      Form → Form → Form → Form → Form → Form → Form → Form) :=
  frameArgs bind fun a b e m s v w r d n =>
  bind (above a m n) fun u => bind (topJoin a e n) fun high =>
  bind (U 0) fun t => bind (condition a b e m t) fun seg =>
  bind (arr (tri a m) t) fun h => bind a fun i =>
  bind (tail a e n (lower a b m v) h i) (body a b e m s v w r d n u high t seg h i)

def lowerMove :=
  lam coord fun c =>
  riseArgs lam fun a b e m _ v w r _ n u _ t _ h i alpha =>
  lam a fun j =>
    let p := app v j
    let z := move a m n u i j b p
    let y := two n j i
    let g := lower a b m v
    let k := six c a m r y b (four u j b i p)
    let q := five k y (refl y) b (refl b) (app v y)
    let corner := five (six c a m r e b (app v e)) e (refl e) b (refl b) (app w b)
    let m₀ := app h (app g y)
    let m₁ := app h (app (upper a e m w) b)
    chain 0 t (app h z) m₀ m₁ (ap h q)
      (chain 0 t m₀ (app h (app g e)) m₁ (app alpha j) (ap h corner))

def upperMove :=
  lam coord fun c =>
  riseArgs lam fun a _ e m _ _ w r _ n u high _ _ h i _ =>
  lam a fun j =>
    let k := six c a m r (two n e i) j (four u e j i (app w j))
    ap h (five k e (app high i) j (refl j) (app w j))

def lowerMoveType := riseArgs all fun a b e m _ v w _ _ n u _ _ _ h i _ =>
  all a fun j => eq (app h (move a m n u i j b (app v j))) (app h (app (upper a e m w) b))
def upperMoveType := riseArgs all fun a _ e m _ _ w _ _ n u _ _ _ h i _ =>
  all a fun j => eq (app h (move a m n u i e j (app w j))) (app h (app (upper a e m w) j))

theorem lowerMoveChecked : Every .empty (lowerMove 0) (arr coord lowerMoveType 0) :=
  validate (by unfold accepts; decide +kernel)
theorem upperMoveChecked : Every .empty (upperMove 0) (arr coord upperMoveType 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.Relative.Shift
