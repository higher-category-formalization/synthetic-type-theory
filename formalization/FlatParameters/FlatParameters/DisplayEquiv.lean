import FlatParameters.DisplaySections

/-! An extensionality witness at each of the two families suffices
for this comparison. At a common universe both are derived. -/
namespace RSTT.FlatParameters
open TT
variable {Γ : Env} {a b p x h f g e t z u : Expr} {i j k : Nat}

namespace Ext

def witness (a b : Expr) := onFamily a (.bind .lam a b)
def use (e f g h : Expr) := Expr.two .app (evaluate e f g) h

theorem via (ha : Judges Γ a (.univ i)) (hb : Judges (Γ.bind a) b (.univ j))
    (he : Judges Γ e (witness a b)) (hf : Judges Γ f (.bind .pi a b))
    (hg : Judges Γ g (.bind .pi a b)) (hh : Judges Γ h (hom a f g)) :
    Judges Γ (use e f g h) (.two .ident f g) := by
  let p := Expr.bind .lam a b
  have k : Judges Γ p (a.fn (.univ j)) := .lam ha hb
  have w := piTyped ha k
  have r := he.app (hf.conv w (.bind (.refl _) (familyBeta a b).symm))
  rw [← sub_replace, sub_first, sub_replace, Expr.sub_wk, sub_replace, Expr.sub_wk] at r
  change Judges Γ _ (onFirst a p f) at r
  have s := r.app (hg.conv w (.bind (.refl _) (familyBeta a b).symm))
  rw [← sub_replace, sub_fn, sub_hom, sub_replace, Expr.sub_wk, sub_replace, Expr.sub_wk] at s
  simp only [sub_replace, Expr.subst, Expr.sub_wk] at s
  exact s.applyFn hh

end Ext

namespace Display

def FExt (x a p h : Expr) := Ext.witness x (fiberBody a p h)
def SExt (x p h : Expr) := Ext.witness x (sectionBody p h)

theorem wkFExt (he : Judges Γ e (FExt x a p h)) (w : Expr) :
    Judges (Γ.bind w) (e.wk 0) (FExt (x.wk 0) (a.wk 0) (p.wk 0) (h.wk 0)) := by
  have t := he.wk w
  rw [wk_subst (FExt _ _ _ _)] at t
  simp only [FExt, Ext.witness, Ext.sub_family, sub, fiberBody, eval, sub_over, sub_wk] at t
  simp only [← wk_subst] at t
  exact t

theorem wkSExt (he : Judges Γ e (SExt x p h)) (w : Expr) :
    Judges (Γ.bind w) (e.wk 0) (SExt (x.wk 0) (p.wk 0) (h.wk 0)) := by
  have t := he.wk w
  rw [wk_subst (SExt _ _ _)] at t
  simp only [SExt, Ext.witness, Ext.sub_family, sub, sectionBody, eval, sub_wk] at t
  simp only [← wk_subst] at t
  exact t

def leftAt (i j : Nat) (x a p h e z : Expr) :=
  let v := twice (rear x a p h) (front j x a p h) z
  Ext.use e v z (.bind .lam x (embedGet i j (a.wk 0) (p.wk 0) (eval h) (eval z)))

def rightAt (j : Nat) (x a p h t u : Expr) :=
  let v := twice (front j x a p h) (rear x a p h) u
  Ext.use t v u (.bind .lam x (.one .refl (eval u)))

def left (i j : Nat) (x a p h e : Expr) :=
  Expr.bind .lam (lifts x a p h)
    (leftAt i j (x.wk 0) (a.wk 0) (p.wk 0) (h.wk 0) (e.wk 0) (.var 0))

def right (j : Nat) (x a p h t : Expr) :=
  Expr.bind .lam (sections x p h)
    (rightAt j (x.wk 0) (a.wk 0) (p.wk 0) (h.wk 0) (t.wk 0) (.var 0))

def compare (i j k : Nat) (x a p h e t : Expr) :=
  let r := lifts x a p h
  let s := sections x p h
  let f := front j x a p h
  Expr.pack (equivType r s) f
    (QuasiInverse.isEquiv (max k (max i j)) (max k j) r s f (rear x a p h)
      (left i j x a p h e) (right j x a p h t))

theorem getCongr {z' : Expr} (j : Nat) (a p y : Expr) (h : Conv z z') :
    Conv (get j a p y z) (get j a p y z') := by
  have t := convFeed (.refl y) h (get j (shift2 a) (shift2 p) (.var 1) (.var 0))
  simp only [sub_get, sub, feed0, feed1, feed2] at t
  exact t

theorem leftBeta (j : Nat) (x a p h z u : Expr) :
    Conv (.two .app (twice (rear x a p h) (front j x a p h) z) u)
      (embed a p (.two .app h u) (get j a p (.two .app h u) (.two .app z u))) :=
  .trans (rearAt _ _ _ _ _ _) (embedCongr _ _ (.refl _) (frontAt _ _ _ _ _ _ _))

theorem rightBeta (j : Nat) (x a p h z u : Expr) :
    Conv (.two .app (twice (front j x a p h) (rear x a p h) z) u) (.two .app z u) :=
  .trans (frontAt _ _ _ _ _ _ _)
    (.trans (getCongr _ _ _ _ (rearAt _ _ _ _ _ _)) (getEmbed _ _ _ _ _))

section
variable (hx : Judges Γ x (.univ k)) (ha : Judges Γ a (.univ i))
    (hp : Judges Γ p (a.fn (.univ j))) (hh : Judges Γ h (x.fn a))
include hx ha hp hh

theorem leftAtTyped (he : Judges Γ e (FExt x a p h)) (hz : Judges Γ z (lifts x a p h)) :
    Judges Γ (leftAt i j x a p h e z) (roundTrip (rear x a p h) (front j x a p h) z) := by
  have v := (rearTyped hx ha hp hh).applyFn ((frontTyped hx ha hp hh).applyFn hz)
  have t := (hh.wkFn x).applyFn Judges.here
  have u := liftAt (liftWk hz x) Judges.here
  have w := liftAt (liftWk v x) Judges.here
  have e' := Judges.ident (overTyped (ha.wk x) (hp.wkFn x) t) w u
  have k := embedGetTyped (ha.wk x) (hp.wkFn x) t u
  refine Ext.via hx (fiberBodyTyped ha hp hh) he v hz (.lam hx (k.conv e' (.two ?_ (.refl _))))
  simp only [twice, Expr.wk, wk_front, wk_rear]
  exact (leftBeta _ _ _ _ _ _ _).symm

theorem rightAtTyped (ht : Judges Γ t (SExt x p h)) (hu : Judges Γ u (sections x p h)) :
    Judges Γ (rightAt j x a p h t u) (roundTrip (front j x a p h) (rear x a p h) u) := by
  have v := (frontTyped hx ha hp hh).applyFn ((rearTyped hx ha hp hh).applyFn hu)
  have z := (hh.wkFn x).applyFn Judges.here
  have r := sectionAt (sectionWk hu x) Judges.here
  have w := sectionAt (sectionWk v x) Judges.here
  have e := Judges.ident ((hp.wkFn x).applyFn z) w r
  refine Ext.via hx (sectionBodyTyped hp hh) ht v hu (.lam hx ((Judges.refl r).conv e (.two ?_ (.refl _))))
  simp only [twice, Expr.wk, wk_front, wk_rear]
  exact (rightBeta _ _ _ _ _ _ _).symm

theorem leftTyped (he : Judges Γ e (FExt x a p h)) :
    Judges Γ (left i j x a p h e) (homotopyId (lifts x a p h) (rear x a p h) (front j x a p h)) := by
  let w := lifts x a p h
  have z := Judges.here (Γ:=Γ) (a:=lifts x a p h)
  rw [wk_lifts] at z
  rw [homotopyId, wk_rear, wk_front]
  exact .lam (liftsTyped hx ha hp hh)
    (leftAtTyped (hx.wk w) (ha.wk w) (hp.wkFn w) (hh.wkFn w) (wkFExt he w) z)

theorem rightTyped (ht : Judges Γ t (SExt x p h)) :
    Judges Γ (right j x a p h t) (homotopyId (sections x p h) (front j x a p h) (rear x a p h)) := by
  let w := sections x p h
  have z := Judges.here (Γ:=Γ) (a:=sections x p h)
  rw [wk_sections] at z
  rw [homotopyId, wk_rear, wk_front]
  exact .lam (sectionsTyped hx hp hh)
    (rightAtTyped (hx.wk w) (ha.wk w) (hp.wkFn w) (hh.wkFn w) (wkSExt ht w) z)

theorem compareTyped (he : Judges Γ e (FExt x a p h)) (ht : Judges Γ t (SExt x p h)) :
    Judges Γ (compare i j k x a p h e t) (equivType (lifts x a p h) (sections x p h)) := by
  have r := liftsTyped hx ha hp hh
  have s := sectionsTyped hx hp hh
  have f := frontTyped hx ha hp hh
  exact packEquiv r s f (QuasiInverse.isEquivTyped r s f (rearTyped hx ha hp hh)
    (leftTyped hx ha hp hh he) (rightTyped hx ha hp hh ht))

end

def comparison (i : Nat) (x a p h : Expr) :=
  compare i i i x a p h
    (Ext.atFamily i x (.bind .lam x (fiberBody a p h)))
    (Ext.atFamily i x (.bind .lam x (sectionBody p h)))

theorem comparisonTyped (hx : Judges Γ x (.univ i)) (ha : Judges Γ a (.univ i))
    (hp : Judges Γ p (a.fn (.univ i))) (hh : Judges Γ h (x.fn a)) :
    Judges Γ (comparison i x a p h) (equivType (lifts x a p h) (sections x p h)) := by
  have u := fiberBodyTyped ha hp hh
  rw [Nat.max_self] at u
  exact compareTyped hx ha hp hh (Ext.atFamilyTyped hx (.lam hx u))
    (Ext.atFamilyTyped hx (.lam hx (sectionBodyTyped hp hh)))

end Display
end RSTT.FlatParameters
