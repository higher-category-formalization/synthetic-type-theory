import FlatParameters.FlatFiberLeft

/-! Compare the forward map with pairing after its argument has
been built using a lifted pairing function. -/
namespace RSTT.FlatParameters
open TT LICS.Mode
variable {Γ : Env} {a b d r f x y t z p : Expr} {i j : Nat}

theorem leftLawTyped (hd : Judges Γ d (.univ i)) (hr : Judges Γ r (.univ j))
    (hf : Judges Γ f (d.fn r)) (hp : Judges Γ p (invertible d r f)) (hx : Judges Γ x d) :
    Judges Γ (leftPath d f p x) (.two .ident (inverseTerm p (.two .app f x)) x) :=
  (leftLaw hd hr hf hp hx).conv (.ident hd (inverseAt hp (hf.applyFn hx)) hx)
    (.two .beta (.trans .beta .fst))

namespace FlatFiber

def movePair (a f y x p : Expr) :=
  Expr.bind .letFlat p
    (.one .refl (forwardPair (a.wk 0) (f.wk 0) (y.wk 0) (x.wk 0) (.one .introFlat (.var 0))))

def moveType (a f y x p : Expr) :=
  Expr.two .ident (twice (forward a f y) (.one .mapFlat (pairMap a f y x)) p)
    (forwardPair a f y x p)

def packPath (a f y x : Expr) := Expr.bind .lam (pathSource (.two .app f x) y)
  (.pack ((right a f y).wk 0) (.one .introFlat (x.wk 0)) (.var 0))

def rightBoxPath (i j : Nat) (a b f y x p : Expr) :=
  let s := pathSource (.two .app f x) y
  let m := pathMap j b (.two .app f x) y
  let u := Expr.two .app m p
  let z := Expr.pack (right a f y) (.one .introFlat x) p
  let k := Expr.two .ap (packPath a f y x) (leftPath s m (.two .flatId (.two .app f x) y) p)
  concat (max i j) (right a f y) (twice (forward a f y) (back j a b f y) z)
    (forwardPair a f y x u) z (movePair a f y x u) k

theorem sub_moveType (s : Sub) (a f y x p : Expr) :
    sub s (moveType a f y x p) =
      moveType (sub s a) (sub s f) (sub s y) (sub s x) (sub s p) := by
  simp only [moveType, twice, sub, sub_forward, sub_forwardPair, sub_pairMap]

theorem packPathBeta (a f y x p : Expr) :
    Conv (.two .app (packPath a f y x) p) (.pack (right a f y) (.one .introFlat x) p) := by
  apply Conv.trans .beta
  simp only [Expr.subst, Expr.sub_wk]; exact .refl _

theorem moveBeta (a f y x p : Expr) :
    Conv (twice (forward a f y) (.one .mapFlat (pairMap a f y x)) (.one .introFlat p))
      (forwardPair a f y x (.one .introFlat p)) :=
  .trans (.two (.refl _) (.trans .mapFlat (.one (pairMapBeta _ _ _ _ _)))) (forwardPack _ _ _ _ _)

section
variable (ha : Judges (Γ.lock flat) a (.univ i)) (hb : Judges (Γ.lock flat) b (.univ j))
    (hf : Judges (Γ.lock flat) f (a.fn b)) (hy : Judges (Γ.lock flat) y b)
    (hx : Judges (Γ.lock flat) x a)
include ha hb hf hy hx

theorem moveTypeTyped (hp : Judges Γ p (pathTarget (.two .app f x) y)) :
    Judges Γ (moveType a f y x p) (.univ (max i j)) :=
  .ident (rightTyped ha hb hf hy)
    ((forwardTyped ha hb hf hy).applyFn ((Judges.mapFlat (pairMapTyped ha hb hf hy hx)).applyFn hp))
    (forwardPairTyped ha hb hf hy hx hp)

theorem movePairTyped (hp : Judges Γ p (pathTarget (.two .app f x) y)) :
    Judges Γ (movePair a f y x p) (moveType a f y x p) := by
  let d := Expr.two .ident (.two .app f x) y
  let w := Expr.one .flat d
  have m := moveTypeTyped (ha.wkLock w) (hb.wkLock w) (hf.lockFn w) (hy.wkLock w) (hx.wkLock w)
    (Judges.here (Γ:=Γ) (a:=w))
  have h : Judges ((Γ.snoc flat d).lock flat) (.var 0) (d.wk 0) := Judges.top (bottom _)
  have k := forwardPairTyped (ha.wkLock d flat) (hb.wkLock d flat) (hf.lockFn d flat)
    (hy.wkLock d flat) (hx.wkLock d flat) (.introFlat h)
  have v := moveTypeTyped (ha.wkLock d flat) (hb.wkLock d flat) (hf.lockFn d flat)
    (hy.wkLock d flat) (hx.wkLock d flat) (.introFlat h)
  have e : branch (moveType (a.wk 0) (f.wk 0) (y.wk 0) (x.wk 0) (.var 0)) =
      moveType (a.wk 0) (f.wk 0) (y.wk 0) (x.wk 0) (.one .introFlat (.var 0)) := by
    have w' (t : Expr) : sub boxTop (t.wk 0) = t.wk 0 := branch_wk t
    simp only [branch, sub_moveType, w']; rfl
  have l := (Judges.refl k).conv v (.two (moveBeta _ _ _ _ _).symm (.refl _))
  have r := Judges.letFlat (LICS.Mode.refl plain) (Judges.ident hb (hf.applyFn hx) hy) m
    (e.symm ▸ l) hp
  rw [← sub_replace, sub_moveType] at r
  simp only [sub_replace, Expr.sub_wk] at r
  exact r

theorem packPathTyped :
    Judges Γ (packPath a f y x) ((pathSource (.two .app f x) y).fn (right a f y)) := by
  let d := pathSource (.two .app f x) y
  have e := eqTyped (hb.wkLock d) (hf.lockFn d) (hy.wkLock d) (.introFlat (hx.wkLock d))
  have k := (Judges.here (Γ:=Γ) (a:=d)).conv e (.two Conv.mapFlat.symm (.refl _))
  have h := pairFiber (.flat (ha.wkLock d)) (.flat (hb.wkLock d)) (.mapFlat (hf.lockFn d))
    (.introFlat (hy.wkLock d)) (.introFlat (hx.wkLock d)) k
  unfold packPath
  rw [Expr.fn, wk_right]
  exact .lam (pathSourceTyped hb (hf.applyFn hx) hy) h

theorem rightBoxPathTyped (hp : Judges Γ p (eqAt f y (.one .introFlat x))) :
    Judges Γ (rightBoxPath i j a b f y x p) (roundTrip (forward a f y) (back j a b f y)
      (.pack (right a f y) (.one .introFlat x) p)) := by
  have s := pathSourceTyped hb (hf.applyFn hx) hy
  have l := pathTargetTyped hb (hf.applyFn hx) hy
  have m := pathMapTyped hb (hf.applyFn hx) hy
  have p' := hp.conv s (.two .mapFlat (.refl _))
  have u := m.applyFn p'
  have v := Judges.flatId hb (hf.applyFn hx) hy
  have q := movePairTyped ha hb hf hy hx u
  have k := (packPathTyped ha hb hf hy hx).ap (inverseAt v u) p' (leftLawTyped s l m v p')
  have z := pairFiber (.flat ha) (.flat hb) (.mapFlat hf) (.introFlat hy) (.introFlat hx) hp
  have t := (forwardTyped ha hb hf hy).applyFn ((backTyped ha hb hf hy).applyFn z)
  have w := forwardPairTyped ha hb hf hy hx u
  have r := rightTyped ha hb hf hy
  have c := q.conv (.ident r t w) (.two (.two (.refl _) (backPack _ _ _ _ _ _ _).symm) (.refl _))
  have e := k.conv (.ident r w z) (.two (packPathBeta _ _ _ _ _) (packPathBeta _ _ _ _ _))
  exact Judges.concat r t w z c e

end
end FlatFiber
end RSTT.FlatParameters
