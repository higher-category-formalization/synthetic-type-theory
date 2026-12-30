import FlatParameters

/-! Checks with open input terms at four independent universe levels. -/
namespace RSTT.FlatParameters.Examples
open TT LICS.Mode
variable {Γ : Env} {x d r y f h t z b : Expr} {i j k l : Nat}

example : ¬ Judges (Γ.bind b) (.two .flatId (.var 0) y) t := blocked .start rfl
example : ¬ Judges (Γ.bind b) (.two .flatId x (.var 0)) t := blocked .finish rfl

example (s : Sub) : sub s (modalNatural i j x d r f z) =
    modalNatural i j (sub s x) (sub s d) (sub s r) (sub s f) (sub s z) :=
  sub_modalNatural _ _ _ _ _ _ _ _

example (hx : Judges (Γ.lock flat) x (.univ k))
    (hy : Judges (Γ.lock flat) y (.univ l)) (hh : Judges (Γ.lock flat) h (x.fn y)) :
    Judges Γ (modalUnit l x y h) (.two .ident
      (.two .app (action y.power x) (.one .introFlat (after x (unitAt y) h)))
      (.one .introFlat (powMap x h))) :=
  modalUnitTyped hx hy hh

variable (hd : Judges (Γ.lock flat) d (.univ i)) (hr : Judges (Γ.lock flat) r (.univ j))
    (hf : Judges (Γ.lock flat) f (d.fn r))
include hd hr hf

example (hx : Judges (Γ.lock flat) x (.univ k)) (hz : Judges Γ z (source d x)) :
    Judges Γ (modalNatural i j x d r f z) (.two .ident
      (.two .app (action r x) (.two .app (.one .mapFlat (postR x d r f)) z))
      (.two .app (.one .mapFlat (postPower x d f)) (.two .app (action d x) z))) :=
  modalNaturalTyped hd hr hf hx hz

example (hy : Judges (Γ.lock flat) y r) :
    Judges Γ (FlatFiber.forward d f y) ((Expr.one .flat (fiber d f y)).fn
      (fiber (.one .flat d) (.one .mapFlat f) (.one .introFlat y))) :=
  FlatFiber.forwardTyped hd hr hf hy

example (hy : Judges (Γ.lock flat) y r) :
    Judges Γ (FlatFiber.back j d r f y) ((fiber (.one .flat d) (.one .mapFlat f) (.one .introFlat y)).fn
      (.one .flat (fiber d f y))) :=
  FlatFiber.backTyped hd hr hf hy

end RSTT.FlatParameters.Examples

namespace RSTT.FlatParameters.Examples
open TT LICS.Mode
variable {Γ : Env} {a b f g l r y : Expr} {i j : Nat}

example (ha : Judges Γ a (.univ i)) (hb : Judges Γ b (.univ j))
    (hf : Judges Γ f (a.fn b)) (hg : Judges Γ g (b.fn a))
    (hl : Judges Γ l (homotopyId a g f)) (hr : Judges Γ r (homotopyId b f g)) :
    Judges Γ (QuasiInverse.isEquiv i j a b f g l r) (invertible a b f) :=
  QuasiInverse.isEquivTyped ha hb hf hg hl hr

example (ha : Judges (Γ.lock flat) a (.univ i)) (hb : Judges (Γ.lock flat) b (.univ j))
    (hf : Judges (Γ.lock flat) f (a.fn b)) (hy : Judges (Γ.lock flat) y b) :
    Judges Γ (FlatFiber.comparison i j a b f y) (invertible (.one .flat (fiber a f y))
      (fiber (.one .flat a) (.one .mapFlat f) (.one .introFlat y)) (FlatFiber.forward a f y)) :=
  FlatFiber.comparisonTyped ha hb hf hy

end RSTT.FlatParameters.Examples
