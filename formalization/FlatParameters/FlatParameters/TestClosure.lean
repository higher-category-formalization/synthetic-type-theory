import FlatParameters.TestSpace

/-! Transfer of propositionality along equivalences and dependent products.
The product argument uses local extensionality at the section type.
At a common level the witness is derived here. -/
namespace RSTT.FlatParameters.Test
open TT LICS.Mode
variable {Γ : Env} {a b c p e x y u v h t : Expr} {i j : Nat}

def pullAt (i j : Nat) (a e c u v : Expr) :=
  let f := Expr.one .fst e
  Image.pull i j a f (.one .snd e) u v (evaluate c (.two .app f u) (.two .app f v))

def pull (i j : Nat) (a e c : Expr) :=
  Expr.bind .lam a (.bind .lam (a.wk 0)
    (pullAt i j (shift2 a) (shift2 e) (shift2 c) (.var 1) (.var 0)))

def hom (x h c u v : Expr) := Expr.bind .lam x
  (evaluate (.two .app (c.wk 0) (Display.eval h)) (Display.eval u) (Display.eval v))

def viaAt (x h c e u v : Expr) := Ext.use e u v (hom x h c u v)

def via (x p h c e : Expr) :=
  let s := Display.sections x p h
  Expr.bind .lam s (.bind .lam (s.wk 0)
    (viaAt (shift2 x) (shift2 h) (shift2 c) (shift2 e) (.var 1) (.var 0)))

def product (i : Nat) (x p h c : Expr) :=
  via x p h c (Ext.atFamily i x (.bind .lam x (Display.sectionBody p h)))

theorem wk_prop (a : Expr) : (prop a).wk 0 = prop (a.wk 0) := by
  simp only [wk_subst, sub_prop]

theorem sub_pointwise (s : Sub) (a p : Expr) :
    sub s (pointwise a p) = pointwise (sub s a) (sub s p) := by
  simp only [pointwise, sub, sub_prop, Display.eval, sub_wk]; rfl

theorem wk_pointwise (a p : Expr) :
    (pointwise a p).wk 0 = pointwise (a.wk 0) (p.wk 0) := by
  simp only [wk_subst, sub_pointwise]

theorem wkProp (hc : Judges Γ c (prop a)) (w : Expr) :
    Judges (Γ.bind w) (c.wk 0) (prop (a.wk 0)) := by
  rw [← wk_prop]
  exact hc.wk w

theorem wkPointwise (hc : Judges Γ c (pointwise a p)) (w : Expr) :
    Judges (Γ.bind w) (c.wk 0) (pointwise (a.wk 0) (p.wk 0)) := by
  rw [← wk_pointwise]
  exact hc.wk w

theorem pointAt (hc : Judges Γ c (pointwise a p)) (ht : Judges Γ t a) :
    Judges Γ (.two .app c t) (prop (.two .app p t)) := by
  have k := hc.app ht
  rw [← sub_replace, sub_prop, sub_replace, Display.evalBeta] at k
  exact k

theorem pullAtTyped (ha : Judges Γ a (.univ i)) (hb : Judges Γ b (.univ j))
    (he : Judges Γ e (equivType a b)) (hc : Judges Γ c (prop b))
    (hu : Judges Γ u a) (hv : Judges Γ v a) :
    Judges Γ (pullAt i j a e c u v) (.two .ident u v) :=
  Image.pullTyped ha hb (.fst he) (equivProof he) hu hv
    (applyProp hc ((Judges.fst he).applyFn hu) ((Judges.fst he).applyFn hv))

theorem pullTyped (ha : Judges Γ a (.univ i)) (hb : Judges Γ b (.univ j))
    (he : Judges Γ e (equivType a b)) (hc : Judges Γ c (prop b)) :
    Judges Γ (pull i j a e c) (prop a) := by
  let z := a.wk 0
  exact .lam ha (.lam (ha.wk a) (pullAtTyped ((ha.wk a).wk z) ((hb.wk a).wk z)
    (wkEquiv (wkEquiv he a) z) (wkProp (wkProp hc a) z)
    ((Judges.here (a:=a)).wk z) (Judges.here (a:=z))))

theorem viaAtTyped (hx : Judges Γ x (.univ i)) (hp : Judges Γ p (y.fn (.univ j)))
    (hh : Judges Γ h (x.fn y)) (hc : Judges Γ c (pointwise y p))
    (he : Judges Γ e (Display.SExt x p h))
    (hu : Judges Γ u (Display.sections x p h)) (hv : Judges Γ v (Display.sections x p h)) :
    Judges Γ (viaAt x h c e u v) (.two .ident u v) := by
  have k := pointAt (wkPointwise hc x) ((hh.wkFn x).applyFn .here)
  have t := applyProp k (Display.sectionAt (Display.sectionWk hu x) .here)
    (Display.sectionAt (Display.sectionWk hv x) .here)
  exact Ext.via hx (Display.sectionBodyTyped hp hh) he hu hv (.lam hx t)

theorem viaTyped (hx : Judges Γ x (.univ i)) (hp : Judges Γ p (y.fn (.univ j)))
    (hh : Judges Γ h (x.fn y)) (hc : Judges Γ c (pointwise y p))
    (he : Judges Γ e (Display.SExt x p h)) :
    Judges Γ (via x p h c e) (prop (Display.sections x p h)) := by
  let s := Display.sections x p h
  let z := s.wk 0
  have hs := Display.sectionsTyped hx hp hh
  have u := (Judges.here (Γ:=Γ) (a:=Display.sections x p h)).wk z
  have v : Judges ((Γ.bind s).bind z) (.var 0) (((Display.sections x p h).wk 0).wk 0) :=
    Judges.here (a:=z)
  simp only [Display.wk_sections] at u v
  exact .lam hs (.lam (hs.wk s) (viaAtTyped ((hx.wk s).wk z) ((hp.wkFn s).wkFn z)
    ((hh.wkFn s).wkFn z) (wkPointwise (wkPointwise hc s) z)
    (Display.wkSExt (Display.wkSExt he s) z) u v))

theorem productTyped (hx : Judges Γ x (.univ i)) (hp : Judges Γ p (y.fn (.univ i)))
    (hh : Judges Γ h (x.fn y)) (hc : Judges Γ c (pointwise y p)) :
    Judges Γ (product i x p h c) (prop (Display.sections x p h)) :=
  viaTyped hx hp hh hc (Ext.atFamilyTyped hx (.lam hx (Display.sectionBodyTyped hp hh)))

theorem propCongr (k : Conv a b) : Conv (prop a) (prop b) :=
  .bind k (.bind (convWk k) (.refl _))

theorem poweredFrom (hx : Judges Γ x (.univ i)) (hp : Judges Γ p (y.power.fn (.univ j)))
    (hh : Judges Γ h (x.fn y))
    (k : Judges Γ c (prop (Display.sections x.power p (powMap x h)))) :
    Judges Γ c (prop (Display.powered x p h)) := by
  refine k.conv (propTyped (Display.poweredTyped hx hp hh))
    (propCongr (.bind (.refl _) (.two (.refl _) ?_)))
  rw [Display.eval, wk_powMap]
  exact powBeta _ _ _

theorem poweredProp (hx : Judges Γ x (.univ i)) (hp : Judges Γ p (y.power.fn (.univ i)))
    (hh : Judges Γ h (x.fn y)) (hc : Judges Γ c (pointwise y.power p)) :
    Judges Γ (product i x.power p (powMap x h) c) (prop (Display.powered x p h)) :=
  poweredFrom hx hp hh (productTyped hx.power hp (powerAction hx hh) hc)

end RSTT.FlatParameters.Test
