import FlatParameters.UnaryPair

/-! A single flat triangle is enough for a flat unary map f.
Compare f(x) with t for t ≤ x. The two possibilities imply
respectively f ≡ 0, or id ≤ f with f(1) = 1. -/
namespace RSTT.FlatParameters.Probes.Comparison
open TT TT.Form TT.Induction Derivation Derivation.Disjunction Derivation.Horn
  Derivation.GluingHorn
set_option maxRecDepth 28000
set_option maxHeartbeats 5400000

def encode (a m f : Form) := lam (tri a m) fun z =>
  pair (pairs a) (app f (fst z)) (fst (snd z))

def sortBack (a m σ : Form) :=
  all (tri a m) fun z => eq z (two σ (fst z) (fst (snd z)))
def sorted (a m σ f : Form) := app (mapSquare a (tri a m) (encode a m f)) σ
def hypothesis (a m σ f : Form) :=
  faces a (pairs a) (leF a m) (geF a m) (sorted a m σ f)
def required (a e m f : Form) := all a fun j => twoBounds m j (app f j) (app f e)

def args (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form →
      Form → Form) :=
  bind (U 0) fun a => bind a fun b => bind a fun e => bind (op a) fun m =>
  bind (lowerBound a b m) fun low => bind (upperBound a e m) fun high =>
  bind (reflexive a m) fun reflex => bind (symmetric a m) fun comm =>
  bind (GluingHorn.set a) fun paths => bind (square a (tri a m)) fun σ =>
  bind (sortBack a m σ) fun back => bind (arr a a) (body a b e m low high reflex comm paths σ back)

def wanted := args all fun a _ e m _ _ _ _ _ σ _ f =>
  arr (hypothesis a m σ f) (required a e m f)
def head := all (U 0) fun a => all a fun e => all (op a) fun m =>
  arr (upperBound a e m) (arr (symmetric a m)
    (all a fun x => arr (ord m e x) (eq x e)))
def topValue := lam (U 0) fun a => lam a fun e => lam (op a) fun m =>
  lam (upperBound a e m) fun v => lam (symmetric a m) fun c =>
  lam a fun x => lam (ord m e x) fun h =>
    chain 0 a x (two m x e) e (back 0 a (two m x e) x (app v x))
      (chain 0 a (two m x e) (two m e x) e (two c x e) h)

def valueAt (a m σ path f r h z : Form) :=
  let p := lam (tri a m) fun x => app r (app (encode a m f) x)
  let y := two σ (fst z) (fst (snd z))
  carry 0 (tri a m) p y (two h (fst z) (fst (snd z))) z (back 0 (tri a m) z y (app path z))

def eitherCase := lam boundType fun bot => lam head fun top =>
  lam moveBoundsType fun mv => lam (result 0) fun choose =>
  args lam fun a b e m low high reflex comm paths σ re f =>
  lam (hypothesis a m σ f) fun h => lam a fun i =>
    let y := app f e
    let z := app f i
    let p := sheaf a (pairs a) (leF a m) (sorted a m σ f)
    let q := sheaf a (pairs a) (geF a m) (sorted a m σ f)
    let out := twoBounds m i z y
    let left := lam p fun v =>
      let eq0 := fun x =>
        let t := atPoint a m x b (app low x)
        let d := valueAt a m σ re f (leF a m) v t
        four (five bot a b m low comm) (app f x) b d (refl b)
      let u := carry 0 a (lam a fun x => ord m x b) b (app low b)
        (two m b i) (back 0 a (two m b i) b (app low i))
      let r := pair (twoBounds m i b b) u (app low b)
      app (four (five mv a m i b z) b y (back 0 a z b (eq0 i)) (back 0 a y b (eq0 e))) r
    let right := lam q fun v =>
      let le := fun x => valueAt a m σ re f (geF a m) v (atPoint a m x x (app reflex x))
      let eq1 := two (five top a e m high comm) y (le e)
      let u := chain 0 a (two m e i) (two m i e) i (two comm e i) (app high i)
      let r := carry 0 a (lam a fun x => ord m x z) i (le i) (two m e i)
        (back 0 a (two m e i) i u)
      let w := pair (twoBounds m i z e) r (app high z)
      app (four (five mv a m i z z) e y (refl z) (back 0 a y e eq1)) w
    let each := fun typ u (l r : Form → Form) =>
      three (five choose p q typ (lam p fun w => l (app left w)) (lam q fun w => r (app right w)))
        (const p u) (const q u) h
    let l := two m y i
    pair out (each (ord m l z) (two paths (two m l z) l) fst fst)
      (each (ord m z y) (two paths (two m z y) z) snd snd)

def withRules := arr boundType (arr head (arr moveBoundsType (arr (result 0) wanted)))
theorem topChecked : Every .empty (topValue 0) (head 0) :=
  validate (by unfold accepts; decide +kernel)
theorem flatChecked : Every .empty (eitherCase 0) (withRules 0) :=
  validate (by unfold accepts; decide +kernel)

def opUse := evaluate (evaluate (eitherCase 0) (bound 0) (topValue 0))
  (moveBounds 0) (Disjunction.choice 0)
def prepare := Expr.two .app (evaluate (evaluate (evaluate (evaluate opUse (I 0) (lo 0))
  (hi 0) (meet 0)) (.basic .botLe) (.basic .leTop)) (.basic .leSelf) (.basic .meetComm))
  (.basic .intervalSet)
def finish := evaluate prepare Triangle.ordering Triangle.retraction

open Transpose
def pathAt (f : Expr) := Expr.subst 0 f (required I hi meet (free 0) 1)
def query (f : Expr) := Expr.subst 0 f (encode I meet (free 0) 1)
def ordered (f : Expr) := Expr.two .app (act 2 Triangle.shape (query f)) Triangle.ordering
def parameters := (pairFaces (ordered (.var 0))).fn (required I hi meet (free 0) 1)

theorem finishTyped (Γ : Env) :
    Judges Γ finish (.bind .pi (arr I I 0) parameters) := by
  have a : Judges Γ (eitherCase 0) (withRules 0) := flatChecked.closed 0 Γ
  have t : Judges Γ opUse (wanted 0) :=
    (((a.app (boundChecked.closed 0 Γ)).app (topChecked.closed 0 Γ)).app
      (boundsChecked.closed 0 Γ)).app (Disjunction.choiceTyped Γ 0)
  have u := (((t.app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app (.basic .meet)
  have l := (((u.app (.basic .botLe)).app (.basic .leTop)).app (.basic .leSelf)).app (.basic .meetComm)
  exact ((l.app (.basic .intervalSet)).app (Triangle.orderingTyped Γ)).app (Triangle.retractionTyped Γ)

end RSTT.FlatParameters.Probes.Comparison
