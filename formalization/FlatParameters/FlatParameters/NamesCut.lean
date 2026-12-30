import FlatParameters.NamesRestriction
import FlatParameters.FamilyRecovery

/-! Restriction of a name uses the path in the decoder fiber.
Whiskering that path and computing composition gives the required equality. -/
namespace RSTT.FlatParameters.Derivation.SmallNames
open TT Products Transpose LICS.Mode
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000
variable {Γ : Env} {n m : Nat} {x y f a p : Expr}

open Categories (names categoryTyped objectsTyped)
variable {r : Expr}

def cut (x y f a r : Expr) :=
  Expr.pack (names y (after y a f)) (after y (.one .fst r) f)
    (.two .ap (pre y x (.univ 0) f) (.one .snd r))

theorem cutTyped (hx : Judges Γ x (.univ n)) (hy : Judges Γ y (.univ m))
    (hf : Judges Γ f (y.fn x)) (ha : Judges Γ a (x.fn (.univ 0)))
    (hr : Judges Γ r (names x a)) :
    Judges Γ (cut x y f a r) (names y (after y a f)) := by
  have u := (hx.post (categoryTyped _) (objectsTyped _)).applyFn hr.fst
  have t := whiskerTyped hy hx (.typeU 0) hf u ha (pathOfFiber hr)
  have c := hy.after hr.fst hf
  have d := hy.post (categoryTyped _) (objectsTyped _)
  have z := hy.after ha hf
  refine pairFiber (hy.fn (categoryTyped Γ)) (hy.fn (.typeU 0)) d z c
    (t.conv (.ident (hy.fn (.typeU 0)) (d.applyFn c) z) (.two ?_ (.refl _)))
  exact (afterCongr y (postBeta _ _ _ _) (.refl f)).trans
    ((afterAssoc _ _ _ _ _).trans (postBeta _ _ _ _).symm)

theorem sub_names (s : Sub) (x a : Expr) : sub s (names x a) = names (sub s x) (sub s a) := by
  simp only [names,sub_fiber,sub_fn,sub_post,
    constSub s (categoryTyped .empty),constSub s (objectsTyped .empty)]

theorem wk_names (x a : Expr) : (names x a).wk 0 = names (x.wk 0) (a.wk 0) := by
  simp only [wk_subst,sub_names]

end RSTT.FlatParameters.Derivation.SmallNames
