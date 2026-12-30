import FlatParameters.FiberComparison.DomainLaws

/-! A pointwise commuting square with vertical equivalences induces
an equivalence of fibers over any specified path between the basepoints.
Each corner may live in its own universe. -/
namespace RSTT.FlatParameters.FiberComparison
open TT
variable {Γ : Env} {a b c u f h v w t p e y d q s z : Expr} {i j k l : Nat}

def commutes (a f h v w : Expr) := Expr.bind .pi a
  (.two .ident (twice (h.wk 0) (v.wk 0) (.var 0)) (twice (w.wk 0) (f.wk 0) (.var 0)))

def component (j l : Nat) (b u w p y d q s z e : Expr) :=
  let a₁ := Expr.two .ident s y
  let a₂ := Expr.two .ident (.two .app w s) (.two .app w y)
  let a₃ := Expr.two .ident z (.two .app w y)
  let a₄ := Expr.two .ident z d
  let first := Image.onPaths j l b w p s y
  let second := Equiv.changeStart l u z (.two .app w s) (.two .app w y) e
  let third := Equiv.changeEnd l u z (.two .app w y) d q
  Equiv.compose j l a₁ a₂ a₄ first (Equiv.compose l l a₂ a₃ a₄ second third)

def family (j l : Nat) (a b u f h v w p e y d q : Expr) :=
  Expr.bind .lam a (component j l (b.wk 0) (u.wk 0) (w.wk 0)
    (p.wk 0) (y.wk 0) (d.wk 0) (q.wk 0) (.two .app (f.wk 0) (.var 0))
    (.two .app ((after a h v).wk 0) (.var 0)) (.two .app (e.wk 0) (.var 0)))

def comparison (i j k l : Nat) (a b c u f h v w t p e y d q : Expr) :=
  let m := family j l a b u f h v w p e y d q
  let n := Over.total (max i j) (max i l) a f (after a h v) y d m
  let r := Domain.comparison i k l a c v h d t
  Equiv.compose (max i j) (max k l) (fiber a f y) (Domain.preType a v h d) (fiber c h d) n r

theorem componentTyped (hb : Judges Γ b (.univ j)) (hu : Judges Γ u (.univ l))
    (hw : Judges Γ w (b.fn u)) (hp : Judges Γ p (invertible b u w))
    (hy : Judges Γ y b) (hd : Judges Γ d u) (hq : Judges Γ q (.two .ident (.two .app w y) d))
    (hs : Judges Γ s b) (hz : Judges Γ z u) (he : Judges Γ e (.two .ident z (.two .app w s))) :
    Judges Γ (component j l b u w p y d q s z e) (equivType (.two .ident s y) (.two .ident z d)) := by
  have x := hw.applyFn hs
  have r := hw.applyFn hy
  have a₁ := Judges.ident hb hs hy
  have a₂ := Judges.ident hu x r
  have a₃ := Judges.ident hu hz r
  have a₄ := Judges.ident hu hz hd
  have first := Image.onPathsTyped hb hu hw hp hs hy
  have second := Equiv.changeStartTyped hu hz x r he
  have third := Equiv.changeEndTyped hu hz r hd hq
  exact Equiv.composeTyped a₁ a₂ a₄ first (Equiv.composeTyped a₂ a₃ a₄ second third)

theorem sub_commutes (r : Sub) (a f h v w : Expr) :
    sub r (commutes a f h v w) =
      commutes (sub r a) (sub r f) (sub r h) (sub r v) (sub r w) := by
  simp only [commutes, twice, sub, sub_wk]; rfl

theorem atPoint (he : Judges Γ e (commutes a f h v w)) (hx : Judges Γ z a) :
    Judges Γ (.two .app e z) (.two .ident (twice h v z) (twice w f z)) := by
  have m := he.app hx
  simp only [twice, Expr.subst, Expr.sub_wk] at m
  exact m

section
variable (ha : Judges Γ a (.univ i)) (hb : Judges Γ b (.univ j)) (hc : Judges Γ c (.univ k))
    (hu : Judges Γ u (.univ l)) (hf : Judges Γ f (a.fn b)) (hh : Judges Γ h (c.fn u))
    (hv : Judges Γ v (a.fn c)) (hw : Judges Γ w (b.fn u))
    (ht : Judges Γ t (invertible a c v)) (hp : Judges Γ p (invertible b u w))
    (he : Judges Γ e (commutes a f h v w)) (hy : Judges Γ y b) (hd : Judges Γ d u)
    (hq : Judges Γ q (.two .ident (.two .app w y) d))
include ha hb hc hu hf hh hv hw ht hp he hy hd hq

omit hc ht in
theorem familyTyped :
    Judges Γ (family j l a b u f h v w p e y d q) (Over.family a f (after a h v) y d) := by
  have m := he.wk a
  rw [wk_subst (commutes _ _ _ _ _), sub_commutes, ← wk_subst, ← wk_subst, ← wk_subst,
    ← wk_subst, ← wk_subst] at m
  have x := Judges.here (Γ:=Γ) (a:=a)
  have r := atPoint m x
  have s := (hf.wkFn a).applyFn x
  have z := ((ha.after hh hv).wkFn a).applyFn x
  have w := (hw.wkFn a).applyFn s
  have k := r.conv (.ident (hu.wk a) z w) (.two (by rw [wk_after]; exact (afterBeta _ _ _ _).symm) (.refl _))
  exact .lam ha (componentTyped (hb.wk a) (hu.wk a) (hw.wkFn a) (wkInvertible hp a)
    (hy.wk a) (hd.wk a) (hq.wk a) s z k)

theorem comparisonTyped :
    Judges Γ (comparison i j k l a b c u f h v w t p e y d q)
      (equivType (fiber a f y) (fiber c h d)) := by
  have m := familyTyped ha hb hu hf hh hv hw hp he hy hd hq
  have n := Over.totalTyped ha hb hu hf (ha.after hh hv) hy hd m
  have r := Domain.comparisonTyped ha hc hu hv hh hd ht
  exact Equiv.composeTyped (fiberTyped ha hb hf hy) (Domain.preTyped ha hu hv hh hd)
    (fiberTyped hc hu hh hd) n r

end
end RSTT.FlatParameters.FiberComparison
