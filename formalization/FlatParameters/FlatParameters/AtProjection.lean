import FlatParameters.DisplayEquiv

/-! Recover the predicate itself from the projection fiber at a point. -/
namespace RSTT.FlatParameters.Display
open TT
variable {Γ : Env} {a p y : Expr} {i j : Nat}

def atPoint (a p y : Expr) := Expr.bind .lam (.two .app p y)
  (embed (a.wk 0) (p.wk 0) (y.wk 0) (.var 0))
def unpack (j : Nat) (a p y : Expr) := Expr.bind .lam (over a p y)
  (get j (a.wk 0) (p.wk 0) (y.wk 0) (.var 0))
def unpackLaw (i j : Nat) (a p y : Expr) := Expr.bind .lam (over a p y)
  (embedGet i j (a.wk 0) (p.wk 0) (y.wk 0) (.var 0))

theorem sub_atPoint (s : Sub) (a p y : Expr) :
    sub s (atPoint a p y) = atPoint (sub s a) (sub s p) (sub s y) := by
  simp only [atPoint, sub, sub_embed, sub_wk]; rfl

theorem sub_unpack (s : Sub) (j : Nat) (a p y : Expr) :
    sub s (unpack j a p y) = unpack j (sub s a) (sub s p) (sub s y) := by
  simp only [unpack, sub, sub_over, sub_get, sub_wk]; rfl

theorem atPointBeta (a p y t : Expr) :
    Conv (.two .app (atPoint a p y) t) (embed a p y t) := by
  apply Conv.trans .beta
  rw [← sub_replace,sub_embed]
  simp only [sub_replace,Expr.sub_wk]
  exact .refl _

theorem unpackBeta (j : Nat) (a p y t : Expr) :
    Conv (.two .app (unpack j a p y) t) (get j a p y t) := by
  apply Conv.trans .beta
  rw [← sub_replace,sub_get]
  simp only [sub_replace,Expr.sub_wk]
  exact .refl _

def pointComparison (i j : Nat) (a p y : Expr) :=
  let u := Expr.two .app p y
  let v := over a p y
  let f := atPoint a p y
  Expr.pack (equivType u v) f (QuasiInverse.isEquiv j (max i j) u v f (unpack j a p y)
    (.bind .lam u (.one .refl (.var 0))) (unpackLaw i j a p y))

section
variable (ha : Judges Γ a (.univ i)) (hp : Judges Γ p (a.fn (.univ j))) (hy : Judges Γ y a)
include ha hp hy

theorem atPointTyped : Judges Γ (atPoint a p y) ((Expr.two .app p y).fn (over a p y)) := by
  apply Judges.lam (hp.applyFn hy)
  rw [wk_over]
  exact embedTyped (ha.wk _) (hp.wkFn _) (hy.wk _) .here

theorem unpackTyped : Judges Γ (unpack j a p y) ((over a p y).fn (.two .app p y)) := by
  apply Judges.lam (overTyped ha hp hy)
  have v : Judges (Γ.bind (over a p y)) (.var 0) (over (a.wk 0) (p.wk 0) (y.wk 0)) := by
    rw [← wk_over]; exact .here
  exact getTyped (ha.wk _) (hp.wkFn _) (hy.wk _) v

theorem pointComparisonTyped :
    Judges Γ (pointComparison i j a p y) (equivType (.two .app p y) (over a p y)) := by
  have u := hp.applyFn hy
  have v := overTyped ha hp hy
  have f := atPointTyped ha hp hy
  have g := unpackTyped ha hp hy
  refine packEquiv u v f (QuasiInverse.isEquivTyped u v f g (.lam u ?_) (.lam v ?_))
  · have k := roundTripTyped (u.wk _) (g.wkFn _) (f.wkFn _) .here
    refine (Judges.refl Judges.here).conv k (.two (Conv.symm ?_) (.refl _))
    simp only [twice,wk_subst,sub_atPoint,sub_unpack]
    exact .trans (.two (.refl _) (atPointBeta _ _ _ _))
      (.trans (unpackBeta _ _ _ _ _) (getEmbed _ _ _ _ _))
  · have k := roundTripTyped (v.wk _) (f.wkFn _) (g.wkFn _) .here
    have z : Judges (Γ.bind (over a p y)) (.var 0) (over (a.wk 0) (p.wk 0) (y.wk 0)) := by
      rw [← wk_over]; exact .here
    refine (embedGetTyped (ha.wk _) (hp.wkFn _) (hy.wk _) z).conv k (.two (Conv.symm ?_) (.refl _))
    simp only [twice,wk_subst,sub_atPoint,sub_unpack]
    simp only [← wk_subst]
    exact .trans (.two (.refl _) (unpackBeta _ _ _ _ _)) (atPointBeta _ _ _ _)

end
end RSTT.FlatParameters.Display
