import FlatParameters.Composition

/-! Naturality of the counit in the codomain, and the comparison
at a composite with the unit. The varying input map can be ordinary. -/
namespace RSTT.FlatParameters
open TT LICS.Mode
variable {Γ : Env} {a b c d r x y f g h p : Expr} {i j k : Nat}

theorem afterCongr {g' f' : Expr} (a : Expr) (u : Conv g g') (v : Conv f f') :
    Conv (after a g f) (after a g' f') := by
  apply Conv.bind (.refl _)
  rw [← rename_succ, ← rename_succ, ← rename_succ, ← rename_succ]
  exact .two (u.ren _) (.two (v.ren _) (.refl _))

theorem whiskerTyped (ha : Judges Γ a (.univ i)) (hb : Judges Γ b (.univ j))
    (hc : Judges Γ c (.univ k)) (hf : Judges Γ f (a.fn b))
    (hg : Judges Γ g (b.fn c)) (hh : Judges Γ h (b.fn c)) (hp : Judges Γ p (.two .ident g h)) :
    Judges Γ (.two .ap (pre a b c f) p) (.two .ident (after a g f) (after a h f)) :=
  ((ha.pre hb hc hf).ap hg hh hp).conv (.ident (ha.fn hc) (ha.after hg hf) (ha.after hh hf))
    (.two (preBeta _ _ _ _ _) (preBeta _ _ _ _ _))

def natural (i j : Nat) (d r x f g : Expr) :=
  let w := Expr.one .repr d
  Expr.two .ap (pre x.power w.power r (powMap x g))
    (matePath j i r w (after w.power f (.one .eps d)))

def upLeft (d r x f g : Expr) :=
  Expr.two .app (underlying r x) (after x (onMaps d r f) g)

def lowRight (d x f g : Expr) :=
  after x.power f (.two .app (underlying d x) g)

section
variable (hd : Judges (Γ.lock flat) d (.univ i)) (hr : Judges (Γ.lock flat) r (.univ j))
    (hx : Judges Γ x (.univ k)) (hf : Judges (Γ.lock flat) f (d.fn r))
    (hg : Judges Γ g (x.fn (.one .repr d)))
include hd hr hx hf hg

theorem upLeftTyped : Judges Γ (upLeft d r x f g) (x.power.fn r) :=
  (ordinaryAction hr hx).applyFn (hx.after (mapsTyped hd hr hf) hg)

omit hr in
theorem lowRightTyped : Judges Γ (lowRight d x f g) (x.power.fn r) :=
  hx.power.after hf.fromLock ((ordinaryAction hd hx).applyFn hg)

/-- εᵣ ∘ (R(f) ∘ g)ᴵ = f ∘ ε_d ∘ gᴵ on maps X → R(d). -/
theorem naturalTyped :
    Judges Γ (natural i j d r x f g) (.two .ident (upLeft d r x f g) (lowRight d x f g)) := by
  let w := Expr.one .repr d
  have hw : Judges (Γ.lock flat) w (.univ i) := .reprT hd.again
  have hk := hw.power.after hf (.eps hd.again)
  have p := whiskerTyped hx.power hw.fromLock.power hr.fromLock (powerAction hx hg)
    (applyMateFlat hr hw hk).fromLock hk.fromLock (matePathTyped hr hw hk)
  refine p.conv (.ident (hx.power.fn hr.fromLock) (upLeftTyped hd hr hx hf hg)
    (lowRightTyped hd hx hf hg)) (.two (preNaturality r w x (onMaps d r f) g).symm ?_)
  exact (afterAssoc _ _ _ _ _).trans (afterCongr _ (.refl _) (actionBeta d x g).symm)

end

theorem afterPowId (x y f : Expr) :
    Conv (after x.power (.bind .lam y (.var 0)) (powMap x f)) (powMap x f) := by
  apply Conv.bind (.refl _)
  rw [wk_powMap]
  exact Conv.trans .beta (powBeta _ _ _)

def unitPath (i : Nat) (x y h : Expr) :=
  Expr.two .ap (pre x.power y.power y.power (powMap x h))
    (matePath i i y.power y (.bind .lam y.power (.var 0)))

def viaUnit (x y h : Expr) :=
  Expr.two .app (underlying y.power x) (after x (unitAt y) h)

/-- Sending η ∘ h through the forward map yields hᴵ. -/
theorem unitPathTyped (hx : Judges Γ x (.univ k)) (hy : Judges (Γ.lock flat) y (.univ i))
    (hh : Judges Γ h (x.fn y)) :
    Judges Γ (unitPath i x y h) (.two .ident (viaUnit x y h) (powMap x h)) := by
  have e : Judges (Γ.lock flat) (.bind .lam y.power (.var 0)) (y.power.fn y.power) :=
    .lam hy.power .here
  have p := whiskerTyped hx.power hy.fromLock.power hy.fromLock.power (powerAction hx hh)
    (applyMateFlat hy.power hy e).fromLock e.fromLock (matePathTyped hy.power hy e)
  have l := (ordinaryAction hy.power hx).applyFn (hx.after (unitTyped hy) hh)
  exact p.conv (.ident (hx.power.fn hy.fromLock.power) l (powerAction hx hh))
    (.two (preNaturality y.power y x (unitAt y) h).symm (afterPowId x y.power h))

end RSTT.FlatParameters
