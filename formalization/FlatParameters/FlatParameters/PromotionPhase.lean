import FlatParameters.PromotionStages

/-! Identify the values at equal intermediate points, allowing both order witnesses to vary. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Interpolation
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

def between (bind : Disjunction.Binder) (m i j z : Form) (k : Form → Form → Form) :=
  bind (ord m j z) fun v => bind (ord m z i) (k v)
def through (a m d : Form) :=
  all a fun i => all a fun j => all a fun z =>
    between all m i j z fun _ _ => two d i j
def agrees (m u i j z y : Form) :=
  between all m i j z fun v w => between all m i j y fun p q =>
    eq (five u i j z v w) (five u i j y p q)

def compareAt := lam (U 0) fun a => lam (op a) fun m => lam (unique a m) fun h =>
  lam (domain a) fun d => lam (through a m d) fun u =>
  lam a fun i => lam a fun j => lam a fun z => lam a fun y => lam (eq z y) fun e =>
    let k := between lam m i j z fun v w => between lam m i j z fun p q =>
      let g := three u i j z
      let l := lam (ord m j z) fun b => two g b w
      chain 0 (two d i j) (two g v w) (two g p w) (two g p q)
        (ap l (four h j z v p)) (ap (app g p) (four h z i w q))
    let b := lam a fun t => lam (eq z t) fun _ => agrees m u i j z t
    induction 0 a z b k y e

def compareType := all (U 0) fun a => all (op a) fun m => arr (unique a m)
  (all (domain a) fun d => all (through a m d) fun u =>
    all a fun i => all a fun j => all a fun z => all a fun y => arr (eq z y) (agrees m u i j z y))

theorem compareChecked : Every .empty (compareAt 0) (compareType 0) :=
  validate (by unfold accepts; decide +kernel)

def phase (a m n l k u : Form) :=
  lam a fun t => lam a fun i => lam a fun j => lam (ord m j i) fun p =>
    five u i j (stage m n i j t) (three l i j t) (four k i j t p)
def first (a m r u : Form) :=
  lam a fun i => lam a fun j => lam (ord m j i) fun p => five u i j j (app r j) p
def last (a m r u : Form) :=
  lam a fun i => lam a fun j => lam (ord m j i) fun p => five u i j i p (app r i)

def faces (bind : Disjunction.Binder)
    (k : Form → Form → Form → Form → Form → Form → Form → Form → Form →
       Form → Form → Form → Form → Form) :=
  bind (U 0) fun a => bind a fun b => bind a fun e =>
  bind (op a) fun m => bind (op a) fun n => bind (reflexive a m) fun r =>
  bind (unique a m) fun h => bind (Interpolation.lower a m n) fun l =>
  bind (Interpolation.upper a m n) fun t => bind (fromPoint a b m n) fun v =>
  bind (toPoint a e m n) fun w => bind (domain a) fun d =>
  bind (through a m d) (k a b e m n r h l t v w d)

def equalOn (a m f g : Form) :=
  all a fun i => all a fun j => all (ord m j i) fun p => eq (three f i j p) (three g i j p)

def beginAt := lam compareType fun c =>
  faces lam fun a b _ m n r h l t v _ d u =>
  lam a fun i => lam a fun j => lam (ord m j i) fun p =>
    let k := four (six c a m h d u i) j (stage m n i j b) j (two v i j)
    four k (three l i j b) (four t i j b p) (app r j) p
def endAt := lam compareType fun c =>
  faces lam fun a _ e m n r h l t _ w d u =>
  lam a fun i => lam a fun j => lam (ord m j i) fun p =>
    let k := four (six c a m h d u i) j (stage m n i j e) i (three w i j p)
    four k (three l i j e) (four t i j e p) p (app r i)

def beginType := faces all fun a b _ m n r _ l t _ _ _ u =>
  equalOn a m (app (phase a m n l t u) b) (first a m r u)
def endType := faces all fun a _ e m n r _ l t _ _ _ u =>
  equalOn a m (app (phase a m n l t u) e) (last a m r u)
theorem beginChecked : Every .empty (beginAt 0) (arr compareType beginType 0) :=
  validate (by unfold accepts; decide +kernel)
theorem endChecked : Every .empty (endAt 0) (arr compareType endType 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.Promotion.Interpolation
