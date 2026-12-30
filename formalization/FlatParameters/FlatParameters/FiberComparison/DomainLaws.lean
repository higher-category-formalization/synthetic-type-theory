import FlatParameters.FiberComparison.DomainShift

/-! Contractibility in a fiber of v gives one inverse law.
The other follows by induction on the path used in transport. -/
namespace RSTT.FlatParameters.Domain
open TT
variable {Γ : Env} {a b c d v h z t : Expr} {i k l : Nat}

def first (i l : Nat) (a c v h d t z : Expr) :=
  let w := preType a v h d
  let u := twice (rear l a c v h d t) (front a c v h d) z
  let y := Expr.one .fst z
  let p := Expr.one .snd z
  let x := Expr.two .app v y
  let e := Expr.two .app (.one .snd (.two .app t x)) (canonical a v y)
  let q := Expr.two .ap (reduce l a c v h d x p) e
  concat (max i l) w u (repack w z) z q (repackPath a (FlatFiber.fiberBody (after a h v) d) z)

def second (k l : Nat) (a c v h d t z : Expr) :=
  let w := fiber c h d
  let u := twice (front a c v h d) (rear l a c v h d t) z
  let x := Expr.one .fst z
  let p := Expr.one .snd z
  let y := chosen t x
  let e := finish k l c h d (.two .app v (.one .fst y)) x (.one .snd y) p
  concat (max k l) w u (repack w z) z e (repackPath c (FlatFiber.fiberBody h d) z)

def left (i l : Nat) (a c v h d t : Expr) :=
  Expr.bind .lam (preType a v h d)
    (first i l (a.wk 0) (c.wk 0) (v.wk 0) (h.wk 0) (d.wk 0) (t.wk 0) (.var 0))

def right (k l : Nat) (a c v h d t : Expr) :=
  Expr.bind .lam (fiber c h d)
    (second k l (a.wk 0) (c.wk 0) (v.wk 0) (h.wk 0) (d.wk 0) (t.wk 0) (.var 0))

def comparison (i k l : Nat) (a c v h d t : Expr) :=
  let u := preType a v h d
  let w := fiber c h d
  let r := front a c v h d
  Expr.pack (equivType u w) r (QuasiInverse.isEquiv (max i l) (max k l) u w
    r (rear l a c v h d t) (left i l a c v h d t) (right k l a c v h d t))

theorem wk_front (a c v h d : Expr) :
    (front a c v h d).wk 0 = front (a.wk 0) (c.wk 0) (v.wk 0) (h.wk 0) (d.wk 0) := by
  simp only [wk_subst, sub_front]

theorem wk_rear (l : Nat) (a c v h d t : Expr) :
    (rear l a c v h d t).wk 0 =
      rear l (a.wk 0) (c.wk 0) (v.wk 0) (h.wk 0) (d.wk 0) (t.wk 0) := by
  simp only [wk_subst, sub_rear]

section
variable (ha : Judges Γ a (.univ i)) (hc : Judges Γ c (.univ k)) (hb : Judges Γ b (.univ l))
    (hv : Judges Γ v (a.fn c)) (hh : Judges Γ h (c.fn b)) (hd : Judges Γ d b)
    (ht : Judges Γ t (invertible a c v))
include ha hc hb hv hh hd ht

theorem firstTyped (hz : Judges Γ z (preType a v h d)) :
    Judges Γ (first i l a c v h d t z) (roundTrip (rear l a c v h d t) (front a c v h d) z) := by
  have w := preTyped ha hb hv hh hd
  have x := hv.applyFn (.fst hz)
  have p := pointOfPre hb hv hh hd hz
  have k := Image.canonicalTyped ha hc hv (.fst hz)
  have q := (reduceTyped ha hc hb hv hh hd x p).ap (.fst (contracts ht x)) k (fiberLaw ht x k)
  have u := (rearTyped ha hc hb hv hh hd ht).applyFn ((frontTyped ha hc hb hv hh hd).applyFn hz)
  have r := repackTyped w hz
  have e := q.conv (.ident w u r)
    (.two (.symm (.trans (.two (.refl _) (goBeta _ _ _ _ _ _)) (rearPack _ _ _ _ _ _ _ _ _)))
      (reduceCanonical _ _ _ _ _ _ _ _))
  exact w.concat u r hz e (repackPathTyped ha (FlatFiber.fiberBodyTyped ha hb (ha.after hh hv) hd) hz)

theorem secondTyped (hz : Judges Γ z (fiber c h d)) :
    Judges Γ (second k l a c v h d t z) (roundTrip (front a c v h d) (rear l a c v h d t) z) := by
  have w := fiberTyped hc hb hh hd
  have y := Judges.fst (contracts ht (Judges.fst hz))
  have e := finishTyped hc hb hh hd (hv.applyFn (.fst y)) (.fst hz) (pathOfFiber y) (pathOfFiber hz)
  have u := (frontTyped ha hc hb hv hh hd).applyFn ((rearTyped ha hc hb hv hh hd ht).applyFn hz)
  have r := repackTyped w hz
  have q := e.conv (.ident w u r) (.two
    (.symm (.trans (.two (.refl _) (.trans (rearBeta _ _ _ _ _ _ _ _) (reduceBeta _ _ _ _ _ _ _ _ _)))
      (frontPack _ _ _ _ _ _ _))) (.refl _))
  exact w.concat u r hz q (repackPathTyped hc (FlatFiber.fiberBodyTyped hc hb hh hd) hz)

theorem leftTyped : Judges Γ (left i l a c v h d t)
    (homotopyId (preType a v h d) (rear l a c v h d t) (front a c v h d)) := by
  let u := preType a v h d
  have z := Judges.here (Γ:=Γ) (a:=preType a v h d)
  rw [wk_preType] at z
  rw [homotopyId, wk_front, wk_rear]
  exact .lam (preTyped ha hb hv hh hd)
    (firstTyped (ha.wk u) (hc.wk u) (hb.wk u) (hv.wkFn u) (hh.wkFn u)
      (hd.wk u) (wkInvertible ht u) z)

theorem rightTyped : Judges Γ (right k l a c v h d t)
    (homotopyId (fiber c h d) (front a c v h d) (rear l a c v h d t)) := by
  let u := fiber c h d
  have z := Judges.here (Γ:=Γ) (a:=fiber c h d)
  rw [wk_fiber] at z
  rw [homotopyId, wk_front, wk_rear]
  exact .lam (fiberTyped hc hb hh hd)
    (secondTyped (ha.wk u) (hc.wk u) (hb.wk u) (hv.wkFn u) (hh.wkFn u)
      (hd.wk u) (wkInvertible ht u) z)

theorem comparisonTyped :
    Judges Γ (comparison i k l a c v h d t)
      (equivType (preType a v h d) (fiber c h d)) := by
  have u := preTyped ha hb hv hh hd
  have w := fiberTyped hc hb hh hd
  have e := frontTyped ha hc hb hv hh hd
  exact packEquiv u w e (QuasiInverse.isEquivTyped u w e
    (rearTyped ha hc hb hv hh hd ht) (leftTyped ha hc hb hv hh hd ht) (rightTyped ha hc hb hv hh hd ht))

end
end RSTT.FlatParameters.Domain
