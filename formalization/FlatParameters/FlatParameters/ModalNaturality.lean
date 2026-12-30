import FlatParameters.Square

/-! The actual square of Axiom 8 equivalences. The vertical maps
are flat postcomposition. Its path is derived at an arbitrary modal
argument. The designated base point is compared separately. -/
namespace RSTT.FlatParameters
open TT LICS.Mode
variable {Γ : Env} {a b d r x y f g h z : Expr} {i j k : Nat}

def postR (x d r f : Expr) := post x (.one .repr d) (onMaps d r f)
def postPower (x d f : Expr) := post x.power d f

def naturalSquare (x d r f z : Expr) :=
  square (underlying r x) (postR x d r f) (postPower x d f) (underlying d x) z

def modalNatural (i j : Nat) (x d r f z : Expr) :=
  liftSquare (underlying r x) (postR x d r f) (postPower x d f) (underlying d x)
    (natural i j (d.wk 0) (r.wk 0) (x.wk 0) (f.wk 0) (.var 0)) z

def modalUnit (i : Nat) (x y h : Expr) :=
  inverseTerm (.two .flatId (viaUnit x y h) (powMap x h)) (.one .introFlat (unitPath i x y h))

theorem wk_subst (t : Expr) : t.wk 0 = sub (Expr.var ∘ Nat.succ) t := by
  rw [← ren_sub, sub_id, rename_succ]

theorem wk_underlying (a b : Expr) :
    (underlying a b).wk 0 = underlying (a.wk 0) (b.wk 0) := by
  rw [wk_subst, wk_subst, wk_subst]
  simp only [underlying, Expr.power, sub_powMap, sub_fn, sub, sub_wk]; rfl

theorem wk_postR (x d r f : Expr) :
    (postR x d r f).wk 0 = postR (x.wk 0) (d.wk 0) (r.wk 0) (f.wk 0) := by
  rw [wk_subst, wk_subst, wk_subst, wk_subst, wk_subst]
  simp only [postR, post, sub_after, sub_fn, sub, sub_wk, maps_sub]; rfl

theorem wk_postPower (x d f : Expr) :
    (postPower x d f).wk 0 = postPower (x.wk 0) (d.wk 0) (f.wk 0) := by
  rw [wk_subst, wk_subst, wk_subst, wk_subst]
  simp only [postPower, post, Expr.power, sub_after, sub_fn, sub, sub_wk]; rfl

section
variable (hd : Judges (Γ.lock flat) d (.univ i)) (hr : Judges (Γ.lock flat) r (.univ j))
    (hf : Judges (Γ.lock flat) f (d.fn r))
include hd hr hf

theorem postRTyped (hx : Judges Γ x (.univ k)) :
    Judges Γ (postR x d r f) ((x.fn (.one .repr d)).fn (x.fn (.one .repr r))) :=
  hx.post (.reprT hd) (mapsTyped hd hr hf)

theorem twiceNatural (hx : Judges Γ x (.univ k)) (hg : Judges Γ g (x.fn (.one .repr d))) :
    Judges Γ (natural i j d r x f g) (.two .ident
      (twice (underlying r x) (postR x d r f) g)
      (twice (postPower x d f) (underlying d x) g)) := by
  have l := (ordinaryAction hr hx).applyFn ((postRTyped hd hr hf hx).applyFn hg)
  have t := (hx.power.post hd.fromLock hf.fromLock).applyFn ((ordinaryAction hd hx).applyFn hg)
  exact (naturalTyped hd hr hx hf hg).conv (.ident (hx.power.fn hr.fromLock) l t)
    (.two (.two (.refl _) (postBeta _ _ _ _).symm) (postBeta _ _ _ _).symm)

theorem modalNaturalTyped (hx : Judges (Γ.lock flat) x (.univ k)) (hz : Judges Γ z (source d x)) :
    Judges Γ (modalNatural i j x d r f z) (naturalSquare x d r f z) := by
  let a := x.fn (.one .repr d)
  refine liftSquareTyped (hx.fn (.reprT hd.again)) (hx.power.fn hr)
    (ordinaryAction hr.again hx) (postRTyped hd.again hr.again hf.again hx)
    (hx.power.post hd hf) (ordinaryAction hd.again hx) ?_ hz
  unfold atTop
  rw [wk_underlying, wk_underlying, wk_postR, wk_postPower]
  have v : Judges ((Γ.snoc flat a).lock flat) (.var 0)
      ((x.wk 0).fn (.one .repr (d.wk 0))) := by
    have u : Judges ((Γ.snoc flat a).lock flat) (.var 0) (a.wk 0) := Judges.top (bottom _)
    unfold a at u; rw [wk_fn] at u; exact u
  exact twiceNatural (hd.wkLock a flat).again (hr.wkLock a flat).again
    (hf.lockFn a flat).again (hx.wkLock a flat) v

end

theorem modalUnitTyped (hx : Judges (Γ.lock flat) x (.univ k))
    (hy : Judges (Γ.lock flat) y (.univ i)) (hh : Judges (Γ.lock flat) h (x.fn y)) :
    Judges Γ (modalUnit i x y h) (.two .ident
      (.two .app (action y.power x) (.one .introFlat (after x (unitAt y) h)))
      (.one .introFlat (powMap x h))) := by
  have k := hx.after (unitTyped hy.again) hh
  have p := (ordinaryAction hy.power.again hx).applyFn k
  have q := powerAction hx hh
  have u := boxPath (hx.power.fn hy.power) p q (unitPathTyped hx hy.again hh)
  have w := (actionTyped hy.power hx).applyFn (.introFlat k)
  exact u.conv (.ident (targetTyped hy.power hx) w (.introFlat q))
    (.two Conv.mapFlat.symm (.refl _))

end RSTT.FlatParameters
