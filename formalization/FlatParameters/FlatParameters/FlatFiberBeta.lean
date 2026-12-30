import FlatParameters.FlatFiber

/-! Reindexing and introduction computations for both directions
of the flat fiber comparison. -/
namespace RSTT.FlatParameters.FlatFiber
open TT

theorem sub_right (s : Sub) (a f y : Expr) :
    sub s (right a f y) = right (sub s a) (sub s f) (sub s y) := by
  simp only [right, sub_fiber, sub]

theorem sub_left (s : Sub) (a f y : Expr) :
    sub s (left a f y) = left (sub s a) (sub s f) (sub s y) := by
  simp only [left, sub_fiber, sub]

theorem sub_forwardPair (s : Sub) (a f y x p : Expr) :
    sub s (forwardPair a f y x p) =
      forwardPair (sub s a) (sub s f) (sub s y) (sub s x) (sub s p) := by
  simp only [forwardPair, inverseTerm, chosen, sub, sub_right]

theorem sub_forwardBox (s : Sub) (a f y t : Expr) :
    sub s (forwardBox a f y t) = forwardBox (sub s a) (sub s f) (sub s y) (sub s t) := by
  simp only [forwardBox, sub, sub_forwardPair]

theorem sub_forwardAt (s : Sub) (a f y z : Expr) :
    sub s (forwardAt a f y z) = forwardAt (sub s a) (sub s f) (sub s y) (sub s z) := by
  simp only [forwardAt, sub, sub_wk, sub_forwardBox]; rfl

theorem sub_forward (s : Sub) (a f y : Expr) :
    sub s (forward a f y) = forward (sub s a) (sub s f) (sub s y) := by
  simp only [forward, sub, sub_wk, sub_left, sub_forwardAt]; rfl

theorem sub_pairMap (s : Sub) (a f y x : Expr) :
    sub s (pairMap a f y x) = pairMap (sub s a) (sub s f) (sub s y) (sub s x) := by
  simp only [pairMap, sub, sub_wk, sub_fiber]; rfl

theorem sub_backBox (s : Sub) (j : Nat) (a b f y x : Expr) :
    sub s (backBox j a b f y x) =
      backBox j (sub s a) (sub s b) (sub s f) (sub s y) (sub s x) := by
  simp only [backBox, sub_after, pathSource, sub_pairMap, sub_pathMap, sub]

theorem sub_backCase (s : Sub) (j : Nat) (a b f y z : Expr) :
    sub s (backCase j a b f y z) =
      backCase j (sub s a) (sub s b) (sub s f) (sub s y) (sub s z) := by
  simp only [backCase, sub_backBox, sub, sub_wk]; rfl

theorem sub_backAt (s : Sub) (j : Nat) (a b f y z : Expr) :
    sub s (backAt j a b f y z) =
      backAt j (sub s a) (sub s b) (sub s f) (sub s y) (sub s z) := by
  simp only [backAt, sub_backCase, sub]

theorem sub_back (s : Sub) (j : Nat) (a b f y : Expr) :
    sub s (back j a b f y) = back j (sub s a) (sub s b) (sub s f) (sub s y) := by
  simp only [back, sub_backAt, sub_right, sub, sub_wk]; rfl

theorem forwardBeta (a f y z : Expr) :
    Conv (.two .app (forward a f y) z) (forwardAt a f y z) := by
  apply Conv.trans .beta
  rw [← sub_replace, sub_forwardAt]
  simp only [sub_replace, Expr.sub_wk]; exact .refl _

theorem forwardIntro (a f y t : Expr) :
    Conv (.two .app (forward a f y) (.one .introFlat t)) (forwardBox a f y t) := by
  apply Conv.trans (forwardBeta _ _ _ _)
  apply Conv.trans .letFlat
  rw [← sub_replace, sub_forwardBox]
  simp only [sub_replace, Expr.sub_wk]; exact .refl _

theorem forwardPack (a f y x p : Expr) :
    Conv (.two .app (forward a f y) (.one .introFlat (.pack (fiber a f y) x p)))
      (forwardPair a f y x (.one .introFlat p)) := by
  apply Conv.trans (forwardIntro _ _ _ _)
  exact .pack (.refl _) (.one .fst)
    (.one (.one (.two (.two (.two (.refl _) .fst) (.refl _)) (.one .snd))))

theorem pairMapBeta (a f y x p : Expr) :
    Conv (.two .app (pairMap a f y x) p) (.pack (fiber a f y) x p) := by
  apply Conv.trans .beta
  simp only [Expr.subst, Expr.sub_wk]; exact .refl _

theorem backBeta (j : Nat) (a b f y z : Expr) :
    Conv (.two .app (back j a b f y) z) (backAt j a b f y z) := by
  apply Conv.trans .beta
  rw [← sub_replace, sub_backAt]
  simp only [sub_replace, Expr.sub_wk]; exact .refl _

theorem backIntro (j : Nat) (a b f y x : Expr) :
    Conv (backCase j a b f y (.one .introFlat x)) (backBox j a b f y x) := by
  apply Conv.trans .letFlat
  rw [← sub_replace, sub_backBox]
  simp only [sub_replace, Expr.sub_wk]; exact .refl _

theorem backPack (j : Nat) (a b f y x p : Expr) :
    Conv (.two .app (back j a b f y) (.pack (right a f y) (.one .introFlat x) p))
      (.two .app (.one .mapFlat (pairMap a f y x)) (.two .app (pathMap j b (.two .app f x) y) p)) := by
  apply Conv.trans (backBeta _ _ _ _ _ _)
  apply Conv.trans (.two (.bind .fst (.refl _)) .snd)
  apply Conv.trans (.two (backIntro _ _ _ _ _ _) (.refl _))
  exact afterBeta _ _ _ _

end RSTT.FlatParameters.FlatFiber
