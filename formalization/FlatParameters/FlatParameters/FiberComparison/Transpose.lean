import FlatParameters.FiberComparison.SquareComparison

/-! The Axiom 8 comparison for flat maps. At η ∘ a and aᴵ the
square gives an equivalence of the fibers of the lifted maps.
The two flat fiber comparisons then move the flat outside. -/
namespace RSTT.FlatParameters
open TT LICS.Mode
variable {Γ : Env} {x y a b f d r h u v p : Expr} {i j k : Nat}

namespace FlatFiber

def backwardsProof (i j : Nat) (a b f y : Expr) :=
  QuasiInverse.isEquiv (max i j) (max i j) (right a f y) (left a f y) (back j a b f y)
    (forward a f y) (rightLawTerm i j a b f y) (leftLawTerm i j a b f y)

def asEquiv (i j : Nat) (a b f y : Expr) :=
  Expr.pack (equivType (left a f y) (right a f y)) (forward a f y) (comparison i j a b f y)

def asInverse (i j : Nat) (a b f y : Expr) :=
  Expr.pack (equivType (right a f y) (left a f y)) (back j a b f y) (backwardsProof i j a b f y)

section
variable (ha : Judges (Γ.lock flat) a (.univ i)) (hb : Judges (Γ.lock flat) b (.univ j))
    (hf : Judges (Γ.lock flat) f (a.fn b)) (hy : Judges (Γ.lock flat) y b)
include ha hb hf hy

theorem asEquivTyped : Judges Γ (asEquiv i j a b f y) (equivType (left a f y) (right a f y)) :=
  packEquiv (leftTyped ha hb hf hy) (rightTyped ha hb hf hy)
    (forwardTyped ha hb hf hy) (comparisonTyped ha hb hf hy)

theorem asInverseTyped : Judges Γ (asInverse i j a b f y) (equivType (right a f y) (left a f y)) := by
  have t := rightTyped ha hb hf hy
  have s := leftTyped ha hb hf hy
  have g := backTyped ha hb hf hy
  exact packEquiv t s g (QuasiInverse.isEquivTyped t s g (forwardTyped ha hb hf hy)
    (rightLawTyped ha hb hf hy) (leftLawTyped ha hb hf hy))

end
end FlatFiber

namespace Transpose

def upper (x d r f : Expr) := Expr.one .mapFlat (postR x d r f)
def lower (x d f : Expr) := Expr.one .mapFlat (postPower x d f)
def naturality (i j k : Nat) (x d r f : Expr) :=
  let a := twice ((action r x).wk 0) ((upper x d r f).wk 0) (.var 0)
  let b := twice ((lower x d f).wk 0) ((action d x).wk 0) (.var 0)
  Expr.bind .lam (source d x) (reverse (max k j) ((target r x).wk 0) a b
    (modalNatural i j (x.wk 0) (d.wk 0) (r.wk 0) (f.wk 0) (.var 0)))

def along (i j k : Nat) (x d r f u v p : Expr) :=
  FiberComparison.comparison (max k i) (max k j) (max k i) (max k j)
    (source d x) (source r x) (target d x) (target r x)
    (upper x d r f) (lower x d f) (action d x) (action r x)
    (.two .tiny d x) (.two .tiny r x) (naturality i j k x d r f) u v p

theorem wk_source (d x : Expr) :
    (source d x).wk 0 = source (d.wk 0) (x.wk 0) := by
  rw [source, Expr.wk, wk_fn]; rfl

section
variable (hd : Judges (Γ.lock flat) d (.univ i)) (hr : Judges (Γ.lock flat) r (.univ j))
    (hf : Judges (Γ.lock flat) f (d.fn r)) (hx : Judges (Γ.lock flat) x (.univ k))
include hd hr hf hx

theorem naturalityTyped : Judges Γ (naturality i j k x d r f)
    (FiberComparison.commutes (source d x) (upper x d r f) (lower x d f) (action d x) (action r x)) := by
  let s := source d x
  have z := Judges.here (Γ:=Γ) (a:=source d x)
  rw [wk_source] at z
  have m := modalNaturalTyped (hd.wkLock s) (hr.wkLock s) (hf.lockFn s) (hx.wkLock s) z
  have left := ((actionTyped hr hx).wkFn s).applyFn
    (((Judges.mapFlat (postRTyped hd.again hr.again hf.again hx)).wkFn s).applyFn .here)
  have right := ((Judges.mapFlat (hx.power.post hd hf)).wkFn s).applyFn
    (((actionTyped hd hx).wkFn s).applyFn .here)
  refine .lam (sourceTyped hd hx) (((targetTyped hr hx).wk s).reverse left right ?_)
  change Judges _ _ (.two .ident (twice ((action r x).wk 0) ((upper x d r f).wk 0) (.var 0))
    (twice ((lower x d f).wk 0) ((action d x).wk 0) (.var 0)))
  unfold upper lower action
  rw [Expr.wk, Expr.wk, Expr.wk, Expr.wk, wk_underlying, wk_underlying, wk_postR, wk_postPower]
  exact m

theorem alongTyped (hu : Judges Γ u (source r x)) (hv : Judges Γ v (target r x))
    (hp : Judges Γ p (.two .ident (.two .app (action r x) u) v)) :
    Judges Γ (along i j k x d r f u v p)
      (equivType (fiber (source d x) (upper x d r f) u) (fiber (target d x) (lower x d f) v)) :=
  FiberComparison.comparisonTyped (sourceTyped hd hx) (sourceTyped hr hx)
    (targetTyped hd hx) (targetTyped hr hx) (.mapFlat (postRTyped hd.again hr.again hf.again hx))
    (.mapFlat (hx.power.post hd hf)) (actionTyped hd hx) (actionTyped hr hx) (.tiny hd hx)
    (.tiny hr hx) (naturalityTyped hd hr hf hx) hu hv hp

end

def left (x y d f h : Expr) :=
  FlatFiber.left (x.fn (.one .repr d)) (postR x d y.power f) (after x (unitAt y) h)

def right (x d f h : Expr) :=
  FlatFiber.left (x.power.fn d) (postPower x d f) (powMap x h)

def comparison (i j k : Nat) (x y d f h : Expr) :=
  let m := max k i
  let n := max k j
  let s := x.fn (.one .repr d)
  let t := x.fn (.one .repr y.power)
  let s' := x.power.fn d
  let t' := x.power.fn y.power
  let g := postR x d y.power f
  let g' := postPower x d f
  let u := after x (unitAt y) h
  let v := powMap x h
  let l := FlatFiber.left s g u
  let r := FlatFiber.left s' g' v
  let l' := FlatFiber.right s g u
  let r' := FlatFiber.right s' g' v
  let e := along i j k x d y.power f (.one .introFlat u) (.one .introFlat v) (modalUnit j x y h)
  let p := FlatFiber.asEquiv m n s t g u
  let q := FlatFiber.asInverse m n s' t' g' v
  Equiv.compose (max m n) (max m n) l l' r p (Equiv.compose (max m n) (max m n) l' r' r e q)

theorem comparisonTyped (hd : Judges (Γ.lock flat) d (.univ i))
    (hy : Judges (Γ.lock flat) y (.univ j))
    (hf : Judges (Γ.lock flat) f (d.fn y.power)) (hx : Judges (Γ.lock flat) x (.univ k))
    (hh : Judges (Γ.lock flat) h (x.fn y)) :
    Judges Γ (comparison i j k x y d f h) (equivType (left x y d f h) (right x d f h)) := by
  have s := hx.fn (Judges.reprT hd.again)
  have t := hx.fn (Judges.reprT hy.power.again)
  have s' := hx.power.fn hd
  have t' := hx.power.fn hy.power
  have g := postRTyped hd.again hy.power.again hf.again hx
  have g' := hx.power.post hd hf
  have u := hx.after (unitTyped hy.again) hh
  have v := powerAction hx hh
  have l := FlatFiber.leftTyped s t g u
  have r := FlatFiber.leftTyped s' t' g' v
  have l' := FlatFiber.rightTyped s t g u
  have r' := FlatFiber.rightTyped s' t' g' v
  have e := alongTyped hd hy.power hf hx (.introFlat u) (.introFlat v) (modalUnitTyped hx hy hh)
  have p := FlatFiber.asEquivTyped s t g u
  have q := FlatFiber.asInverseTyped s' t' g' v
  exact Equiv.composeTyped l l' r p (Equiv.composeTyped l' r' r e q)

end Transpose
end RSTT.FlatParameters
