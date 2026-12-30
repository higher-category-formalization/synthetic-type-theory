import FlatParameters.FiberComparison.Domain

/-! Terms of the comparison and its inverse for change of domain. -/
namespace RSTT.FlatParameters
open TT
variable {Γ : Env} {a b c d v h x y z p q t w : Expr} {i k l : Nat}

theorem convSub {s t : Sub} (e : ∀ i, Conv (s i) (t i)) (x : Expr) : Conv (sub s x) (sub t x) := by
  induction x generalizing s t with
  | var i => exact e i
  | one _ _ u => exact .one (u e)
  | two _ _ _ u v => exact .two (u e) (v e)
  | pack _ _ _ u v w => exact .pack (u e) (v e) (w e)
  | bind _ _ _ u v =>
    refine Conv.bind (u e) (v ?_)
    intro i
    cases i with
    | zero => exact .refl _
    | succ i => exact convWk (e i)
  | _ => exact .refl _

theorem convFeed {x' y' : Expr} (hx : Conv x x') (hy : Conv y y') (z : Expr) :
    Conv (sub (feed x y) z) (sub (feed x' y') z) := by
  apply convSub
  rintro (_|_|i)
  · exact hy
  · rw [feed1, feed1]; exact hx
  · have k (a b : Expr) : feed a b (i+2) = Expr.var i := by
      change sub (replaceAt 0 b) ((replaceAt 0 a (i+1)).wk 0) = _
      rw [sub_replace, Expr.sub_wk]; simp [replaceAt]
    rw [k,k]; exact .refl _

namespace Domain

theorem convReduce {x' p' : Expr} (l : Nat) (a c v h d : Expr) (u : Conv x x') (w : Conv p p') :
    Conv (reduce l a c v h d x p) (reduce l a c v h d x' p') := by
  have e := convFeed u w
    (reduce l (shift2 a) (shift2 c) (shift2 v) (shift2 h) (shift2 d) (.var 1) (.var 0))
  simp only [sub_reduce, sub, feed0, feed1, feed2] at e
  exact e

theorem convUndo {y' q' : Expr} (l : Nat) (a c v h d x p : Expr) (u : Conv y y') (w : Conv q q') :
    Conv (undo l a c v h d x y q p) (undo l a c v h d x y' q' p) := by
  have e := convFeed u w (undo l (shift2 a) (shift2 c) (shift2 v) (shift2 h)
    (shift2 d) (shift2 x) (.var 1) (.var 0) (shift2 p))
  simp only [sub_undo, sub, feed0, feed1, feed2] at e
  exact e

theorem rearPack (l : Nat) (a c v h d t x p : Expr) :
    Conv (.two .app (rear l a c v h d t) (.pack (fiber c h d) x p))
      (.two .app (reduce l a c v h d x p) (chosen t x)) :=
  .trans (rearBeta _ _ _ _ _ _ _ _)
    (.two (convReduce _ _ _ _ _ _ .fst .snd) (.one (.two (.refl _) .fst)))

theorem reduceCanonical (l : Nat) (a c v h d y p : Expr) :
    Conv (.two .app (reduce l a c v h d (.two .app v y) p) (canonical a v y))
      (.pack (preType a v h d) y p) :=
  .trans (reduceBeta _ _ _ _ _ _ _ _ _)
    (.trans (convUndo _ _ _ _ _ _ _ _ .fst .snd)
      (.pack (.refl _) (.refl _) (shiftRefl _ _ _ _ _ _)))

theorem frontPack (a c v h d y p : Expr) :
    Conv (.two .app (front a c v h d) (.pack (preType a v h d) y p))
      (.pack (fiber c h d) (.two .app v y) p) :=
  .trans (goBeta _ _ _ _ _ _) (.pack (.refl _) (.two (.refl _) .fst) .snd)

section
variable (ha : Judges Γ a (.univ i)) (hc : Judges Γ c (.univ k)) (hb : Judges Γ b (.univ l))
    (hv : Judges Γ v (a.fn c)) (hh : Judges Γ h (c.fn b)) (hd : Judges Γ d b)
include ha hc hb hv hh hd

omit hc in
theorem preTyped : Judges Γ (preType a v h d) (.univ (max i l)) :=
  fiberTyped ha hb (ha.after hh hv) hd

omit ha hc in
theorem pointOfPre (hz : Judges Γ z (preType a v h d)) :
    Judges Γ (.one .snd z) (point h d (.two .app v (.one .fst z))) :=
  (pathOfFiber hz).conv (.ident hb (hh.applyFn (hv.applyFn (.fst hz))) hd)
    (.two (afterBeta _ _ _ _) (.refl _))

omit ha in
theorem goTyped (hz : Judges Γ z (preType a v h d)) : Judges Γ (go c v h d z) (fiber c h d) :=
  pairFiber hc hb hh hd (hv.applyFn (.fst hz)) (pointOfPre hb hv hh hd hz)

theorem frontTyped : Judges Γ (front a c v h d) ((preType a v h d).fn (fiber c h d)) := by
  let u := preType a v h d
  have z := Judges.here (Γ:=Γ) (a:=preType a v h d)
  rw [wk_preType] at z
  rw [Expr.fn, wk_fiber]
  exact .lam (preTyped ha hb hv hh hd)
    (goTyped (hc.wk u) (hb.wk u) (hv.wkFn u) (hh.wkFn u) (hd.wk u) z)

theorem undoTyped (hx : Judges Γ x c) (hy : Judges Γ y a)
    (hq : Judges Γ q (.two .ident (.two .app v y) x)) (hp : Judges Γ p (point h d x)) :
    Judges Γ (undo l a c v h d x y q p) (preType a v h d) := by
  have s := (shiftTyped hc hb hh hd (hv.applyFn hy) hx hq).applyFn hp
  have k := ha.after hh hv
  exact pairFiber ha hb k hd hy
    (s.conv (.ident hb (k.applyFn hy) hd) (.two (afterBeta _ _ _ _).symm (.refl _)))

theorem reduceTyped (hx : Judges Γ x c) (hp : Judges Γ p (point h d x)) :
    Judges Γ (reduce l a c v h d x p) ((fiber a v x).fn (preType a v h d)) := by
  let u := fiber a v x
  have z := Judges.here (Γ:=Γ) (a:=fiber a v x)
  rw [wk_fiber] at z
  rw [Expr.fn, wk_preType]
  exact .lam (fiberTyped ha hc hv hx)
    (undoTyped (ha.wk u) (hc.wk u) (hb.wk u) (hv.wkFn u) (hh.wkFn u) (hd.wk u)
      (hx.wk u) (.fst z) (pathOfFiber z) (hp.wk u))

theorem fromTyped (ht : Judges Γ t (invertible a c v)) (hz : Judges Γ z (fiber c h d)) :
    Judges Γ (fromAt l a c v h d t z) (preType a v h d) :=
  (reduceTyped ha hc hb hv hh hd (.fst hz) (pathOfFiber hz)).applyFn (.fst (contracts ht (.fst hz)))

theorem rearTyped (ht : Judges Γ t (invertible a c v)) :
    Judges Γ (rear l a c v h d t) ((fiber c h d).fn (preType a v h d)) := by
  let u := fiber c h d
  have z := Judges.here (Γ:=Γ) (a:=fiber c h d)
  rw [wk_fiber] at z
  rw [Expr.fn, wk_preType]
  exact .lam (fiberTyped hc hb hh hd)
    (fromTyped (ha.wk u) (hc.wk u) (hb.wk u) (hv.wkFn u) (hh.wkFn u) (hd.wk u)
      (wkInvertible ht u) z)

end
end Domain
end RSTT.FlatParameters
