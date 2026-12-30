import FlatParameters.FiberComparison.Over

/-! The two path calculations for the comparison over a fixed base. -/
namespace RSTT.FlatParameters.Over
open TT
variable {Γ : Env} {a b c f h y d x z e u p q : Expr} {i j l : Nat}

def together (n : Nat) (a f y z u p : Expr) :=
  let w := fiber a f y
  let m := Expr.two .ap (FlatFiber.pairMap a f y (.one .fst z)) p
  let t := repackPath a (FlatFiber.fiberBody f y) z
  concat n w u (repack w z) z m t

theorem togetherTyped (ha : Judges Γ a (.univ i)) (hb : Judges Γ b (.univ j))
    (hf : Judges Γ f (a.fn b)) (hy : Judges Γ y b)
    (hz : Judges Γ z (fiber a f y)) (hu : Judges Γ u (fiber a f y))
    (hq : Judges Γ q (.two .ident (.two .app f (.one .fst z)) y))
    (hp : Judges Γ p (.two .ident q (.one .snd z)))
    (c : Conv u (.pack (fiber a f y) (.one .fst z) q)) :
    Judges Γ (together (max i j) a f y z u p) (.two .ident u z) := by
  have w := fiberTyped ha hb hf hy
  have h := (QuasiInverse.pairFnTyped ha hb hf hy (.fst hz)).ap hq (pathOfFiber hz) hp
  have v := repackTyped w hz
  have m := h.conv (.ident w hu v)
    (.two (.trans (FlatFiber.pairMapBeta _ _ _ _ _) c.symm) (FlatFiber.pairMapBeta _ _ _ _ _))
  exact w.concat hu v hz m (repackPathTyped ha (FlatFiber.fiberBodyTyped ha hb hf hy) hz)

def first (n : Nat) (a f h y d e z : Expr) :=
  let x := Expr.one .fst z
  let p := Expr.one .snd z
  let t := Expr.two .app e x
  let k := leftPath (.two .ident (.two .app f x) y) (.one .fst t) (.one .snd t) p
  together n a f y z (twice (rear a f h y d e) (front a f h y d e) z) k

def second (n : Nat) (a f h y d e z : Expr) :=
  let k := counitPath (.one .snd (.two .app e (.one .fst z))) (.one .snd z)
  together n a h d z (twice (front a f h y d e) (rear a f h y d e) z) k

def left (n : Nat) (a f h y d e : Expr) :=
  Expr.bind .lam (fiber a f y) (first n (a.wk 0) (f.wk 0) (h.wk 0)
    (y.wk 0) (d.wk 0) (e.wk 0) (.var 0))

def right (n : Nat) (a f h y d e : Expr) :=
  Expr.bind .lam (fiber a h d) (second n (a.wk 0) (f.wk 0) (h.wk 0)
    (y.wk 0) (d.wk 0) (e.wk 0) (.var 0))

def total (m n : Nat) (a f h y d e : Expr) :=
  let u := fiber a f y
  let v := fiber a h d
  let t := front a f h y d e
  Expr.pack (equivType u v) t (QuasiInverse.isEquiv m n u v t (rear a f h y d e)
    (left m a f h y d e) (right n a f h y d e))

section
variable (ha : Judges Γ a (.univ i)) (hb : Judges Γ b (.univ j)) (hc : Judges Γ c (.univ l))
    (hf : Judges Γ f (a.fn b)) (hh : Judges Γ h (a.fn c))
    (hy : Judges Γ y b) (hd : Judges Γ d c) (he : Judges Γ e (family a f h y d))
include ha hb hc hf hh hy hd he

theorem firstTyped (hz : Judges Γ z (fiber a f y)) :
    Judges Γ (first (max i j) a f h y d e z)
      (roundTrip (rear a f h y d e) (front a f h y d e) z) := by
  have u := (rearTyped ha hb hc hf hh hy hd he).applyFn
    ((frontTyped ha hb hc hf hh hy hd he).applyFn hz)
  have k := atPoint he (.fst hz)
  have t := equivProof k
  have s := pathOfFiber hz
  have r := inverseAt t ((Judges.fst k).applyFn s)
  have p := leftLawTyped (.ident hb (hf.applyFn (.fst hz)) hy)
    (.ident hc (hh.applyFn (.fst hz)) hd) (.fst k) t s
  exact togetherTyped ha hb hf hy hz u r p
    (.trans (.two (.refl _) (frontBeta _ _ _ _ _ _ _)) (rearPack _ _ _ _ _ _ _ _))

theorem secondTyped (hz : Judges Γ z (fiber a h d)) :
    Judges Γ (second (max i l) a f h y d e z)
      (roundTrip (front a f h y d e) (rear a f h y d e) z) := by
  have u := (frontTyped ha hb hc hf hh hy hd he).applyFn
    ((rearTyped ha hb hc hf hh hy hd he).applyFn hz)
  have k := atPoint he (.fst hz)
  have t := equivProof k
  have s := pathOfFiber hz
  have r := (Judges.fst k).applyFn (inverseAt t s)
  exact togetherTyped ha hc hh hd hz u r (rightLaw t s)
    (.trans (.two (.refl _) (rearBeta _ _ _ _ _ _ _)) (frontPack _ _ _ _ _ _ _ _))

theorem leftTyped : Judges Γ (left (max i j) a f h y d e)
    (homotopyId (fiber a f y) (rear a f h y d e) (front a f h y d e)) := by
  let w := fiber a f y
  have z := Judges.here (Γ:=Γ) (a:=fiber a f y)
  rw [wk_fiber] at z
  rw [homotopyId, wk_front, wk_rear]
  exact .lam (fiberTyped ha hb hf hy)
    (firstTyped (ha.wk w) (hb.wk w) (hc.wk w) (hf.wkFn w) (hh.wkFn w)
      (hy.wk w) (hd.wk w) (wkFamily he w) z)

theorem rightTyped : Judges Γ (right (max i l) a f h y d e)
    (homotopyId (fiber a h d) (front a f h y d e) (rear a f h y d e)) := by
  let w := fiber a h d
  have z := Judges.here (Γ:=Γ) (a:=fiber a h d)
  rw [wk_fiber] at z
  rw [homotopyId, wk_front, wk_rear]
  exact .lam (fiberTyped ha hc hh hd)
    (secondTyped (ha.wk w) (hb.wk w) (hc.wk w) (hf.wkFn w) (hh.wkFn w)
      (hy.wk w) (hd.wk w) (wkFamily he w) z)

theorem totalTyped : Judges Γ (total (max i j) (max i l) a f h y d e)
    (equivType (fiber a f y) (fiber a h d)) := by
  have u := fiberTyped ha hb hf hy
  have v := fiberTyped ha hc hh hd
  have t := frontTyped ha hb hc hf hh hy hd he
  exact packEquiv u v t (QuasiInverse.isEquivTyped u v t (rearTyped ha hb hc hf hh hy hd he)
    (leftTyped ha hb hc hf hh hy hd he) (rightTyped ha hb hc hf hh hy hd he))

end
end RSTT.FlatParameters.Over
