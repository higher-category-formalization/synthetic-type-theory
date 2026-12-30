import FlatParameters.Rebox

/-! Composition on open TT terms. The counit formula is natural in
the source by computation, without a function extensionality rule. -/
namespace RSTT.FlatParameters
open TT LICS.Mode
variable {Γ : Env} {a b c d r x y f g h p : Expr} {i j k : Nat}

def after (a g f : Expr) := Expr.bind .lam a
  (.two .app (g.wk 0) (.two .app (f.wk 0) (.var 0)))

def post (a b g : Expr) := Expr.bind .lam (a.fn b) (after (a.wk 0) (g.wk 0) (.var 0))
def pre (a b c f : Expr) := Expr.bind .lam (b.fn c) (after (a.wk 0) (.var 0) (f.wk 0))

theorem sub_after (s : Sub) (a g f : Expr) :
    sub s (after a g f) = after (sub s a) (sub s g) (sub s f) := by
  simp only [after, sub, sub_wk]; rfl

theorem wk_after (a g f : Expr) :
    (after a g f).wk 0 = after (a.wk 0) (g.wk 0) (f.wk 0) := by
  rw [← rename_succ, ← rename_succ, ← rename_succ, ← rename_succ]
  simp only [after, rename, ren_wk]; rfl

theorem Judges.after (ha : Judges Γ a (.univ i)) (hg : Judges Γ g (b.fn c))
    (hf : Judges Γ f (a.fn b)) : Judges Γ (after a g f) (a.fn c) :=
  .lam ha ((hg.wkFn a).applyFn ((hf.wkFn a).applyFn .here))

theorem Judges.post (ha : Judges Γ a (.univ i)) (hb : Judges Γ b (.univ j))
    (hg : Judges Γ g (b.fn c)) : Judges Γ (post a b g) ((a.fn b).fn (a.fn c)) := by
  let d := a.fn b
  have t : Judges (Γ.bind d) (.var 0) ((a.wk 0).fn (b.wk 0)) := by
    rw [← wk_fn]; exact .here
  rw [Expr.fn, wk_fn]
  exact .lam (ha.fn hb) ((ha.wk d).after (hg.wkFn d) t)

theorem Judges.pre (ha : Judges Γ a (.univ i)) (hb : Judges Γ b (.univ j))
    (hc : Judges Γ c (.univ k)) (hf : Judges Γ f (a.fn b)) :
    Judges Γ (pre a b c f) ((b.fn c).fn (a.fn c)) := by
  let d := b.fn c
  have t : Judges (Γ.bind d) (.var 0) ((b.wk 0).fn (c.wk 0)) := by
    rw [← wk_fn]; exact .here
  rw [Expr.fn, wk_fn]
  exact .lam (hb.fn hc) ((ha.wk d).after t (hf.wkFn d))

theorem postBeta (a b g f : Expr) :
    Conv (.two .app (post a b g) f) (after a g f) := by
  apply Conv.trans .beta
  rw [← sub_replace, sub_after, sub_replace, Expr.sub_wk, sub_replace, Expr.sub_wk]
  exact .refl _

theorem preBeta (a b c f g : Expr) :
    Conv (.two .app (pre a b c f) g) (after a g f) := by
  apply Conv.trans .beta
  rw [← sub_replace, sub_after, sub_replace, Expr.sub_wk, sub_replace, sub_replace, Expr.sub_wk]
  exact .refl _

theorem afterBeta (a g f x : Expr) :
    Conv (.two .app (after a g f) x) (.two .app g (.two .app f x)) := by
  apply Conv.trans .beta
  simp only [Expr.subst, Expr.sub_wk]
  exact .refl _

theorem afterAssoc (a b h g f : Expr) :
    Conv (after a (after b h g) f) (after a h (after a g f)) := by
  apply Conv.bind (.refl _)
  rw [wk_after, wk_after]
  exact (afterBeta _ _ _ _).trans (.two (.refl _) (afterBeta _ _ _ _).symm)

theorem sub_powMap (s : Sub) (a g : Expr) :
    sub s (powMap a g) = powMap (sub s a) (sub s g) := by
  simp only [powMap, Expr.power, sub_fn, sub, sub_wk]; rfl

theorem wk_powMap (a g : Expr) :
    (powMap a g).wk 0 = powMap (a.wk 0) (g.wk 0) := by
  rw [← rename_succ, ← rename_succ, ← rename_succ]
  simp only [powMap, Expr.power, ren_fn, rename, ren_wk]; rfl

theorem powBeta (a g x : Expr) :
    Conv (.two .app (powMap a g) x) (after (.basic .interval) g x) := by
  apply Conv.trans .beta
  rw [← sub_replace]
  simp only [sub, sub_wk, sub_replace, Expr.sub_wk]
  exact .refl _

theorem powAfter (a b g f : Expr) :
    Conv (powMap a (after a g f)) (after a.power (powMap b g) (powMap a f)) := by
  have h : powMap a (after a g f) =
      Expr.bind .lam a.power (after (.basic .interval) (after (a.wk 0) (g.wk 0) (f.wk 0)) (.var 0)) := by
    change Expr.bind .lam a.power (after (.basic .interval) ((after a g f).wk 0) (.var 0)) = _
    rw [wk_after]
  rw [h]
  apply Conv.bind (.refl _)
  rw [wk_powMap, wk_powMap]
  apply Conv.trans (afterAssoc _ _ _ _ _)
  apply Conv.symm
  exact (Conv.two (.refl _) (powBeta _ _ _)).trans (powBeta _ _ _)

theorem actionBeta (a b g : Expr) :
    Conv (.two .app (underlying a b) g) (after b.power (.one .eps a) (powMap b g)) := by
  have k : underlying a b = Expr.bind .lam (b.fn (.one .repr a))
      (after (b.wk 0).power (.one .eps (a.wk 0)) (powMap (b.wk 0) (.var 0))) := by
    unfold after
    rw [wk_powMap]; rfl
  rw [k]
  apply Conv.trans .beta
  rw [← sub_replace, sub_after, sub_powMap]
  simp only [Expr.power, sub_fn, sub, sub_replace, Expr.sub_wk]
  exact .refl _

theorem preNaturality (a b x g f : Expr) :
    Conv (.two .app (underlying a x) (after x g f))
      (after x.power (.two .app (underlying a b) g) (powMap x f)) := by
  apply Conv.trans (actionBeta _ _ _)
  have c := powAfter x b g f
  have t := actionBeta a b g
  have m := afterAssoc x.power b.power (.one .eps a) (powMap b g) (powMap x f)
  apply Conv.trans _ (Conv.trans m.symm _)
  · exact .bind (.refl _) (.two (.refl _) (.two (by
      rw [← rename_succ, ← rename_succ]; exact c.ren _) (.refl _)))
  · exact .bind (.refl _) (.two (by
      rw [← rename_succ, ← rename_succ]; exact t.symm.ren _) (.refl _))

end RSTT.FlatParameters
