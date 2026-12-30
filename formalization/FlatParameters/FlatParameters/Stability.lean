import FlatParameters.ModalNaturality

/-! Raw reindexing of the comparison paths, including their proofs
beneath the branch of a flat eliminator. -/
namespace RSTT.FlatParameters
open TT

theorem sub_underlying (s : Sub) (a b : Expr) :
    sub s (underlying a b) = underlying (sub s a) (sub s b) := by
  simp only [underlying, Expr.power, sub_powMap, sub_fn, sub, sub_wk]; rfl

theorem sub_pre (s : Sub) (a b c f : Expr) :
    sub s (pre a b c f) = pre (sub s a) (sub s b) (sub s c) (sub s f) := by
  simp only [pre, sub, sub_after, sub_wk, sub_fn]; rfl

theorem sub_post (s : Sub) (a b g : Expr) :
    sub s (post a b g) = post (sub s a) (sub s b) (sub s g) := by
  simp only [post, sub, sub_after, sub_wk, sub_fn]; rfl

theorem sub_rebox (s : Sub) (z : Expr) :
    sub s (rebox z) = rebox (sub s z) := rfl

theorem sub_liftedBeta (s : Sub) (i j : Nat) (a b f : Expr) :
    sub s (liftedBeta i j a b f) = liftedBeta i j (sub s a) (sub s b) (sub s f) := by
  simp only [liftedBeta, concat_sub, target, Expr.power, sub_fn, sub, sub_action, sub_rebox,
    inverseTerm, chosen, mate_sub, counitPath]

theorem sub_matePath (s : Sub) (i j : Nat) (a b f : Expr) :
    sub s (matePath i j a b f) = matePath i j (sub s a) (sub s b) (sub s f) := by
  simp only [matePath, applyMate, sub, sub_pathMap, sub_liftedBeta, sub_fn,
    Expr.power, sub_underlying, mate_sub]

theorem sub_natural (s : Sub) (i j : Nat) (d r x f g : Expr) :
    sub s (natural i j d r x f g) =
      natural i j (sub s d) (sub s r) (sub s x) (sub s f) (sub s g) := by
  simp only [natural, sub, sub_pre, Expr.power, sub_fn, sub_powMap, sub_matePath, sub_after]

theorem sub_unitPath (s : Sub) (i : Nat) (x y h : Expr) :
    sub s (unitPath i x y h) = unitPath i (sub s x) (sub s y) (sub s h) := by
  simp only [unitPath, sub, sub_pre, Expr.power, sub_fn, sub_powMap, sub_matePath]; rfl

theorem sub_liftSquare (s : Sub) (g f v h p z : Expr) :
    sub s (liftSquare g f v h p z) =
      liftSquare (sub s g) (sub s f) (sub s v) (sub s h) (sub (lift s) p) (sub s z) := by
  simp only [liftSquare, inverseTerm, chosen, atTop, twice, sub, sub_wk]; rfl

theorem sub_modalNatural (s : Sub) (i j : Nat) (x d r f z : Expr) :
    sub s (modalNatural i j x d r f z) =
      modalNatural i j (sub s x) (sub s d) (sub s r) (sub s f) (sub s z) := by
  simp only [modalNatural, sub_liftSquare, sub_underlying, postR, postPower, sub_post,
    maps_sub, Expr.power, sub_fn, sub, sub_natural, sub_wk]; rfl

theorem sub_naturalSquare (s : Sub) (x d r f z : Expr) :
    sub s (naturalSquare x d r f z) =
      naturalSquare (sub s x) (sub s d) (sub s r) (sub s f) (sub s z) := by
  simp only [naturalSquare, square, twiceFlat, twice, sub_underlying, postR, postPower,
    sub_post, maps_sub, Expr.power, sub_fn, sub]

theorem sub_modalUnit (s : Sub) (i : Nat) (x y h : Expr) :
    sub s (modalUnit i x y h) = modalUnit i (sub s x) (sub s y) (sub s h) := by
  simp only [modalUnit, inverseTerm, chosen, viaUnit, sub, sub_underlying, sub_after, unit_sub,
    sub_powMap, sub_unitPath, Expr.power, sub_fn]

end RSTT.FlatParameters
