import TriangulatedModel.BasedInduction

/-! # Substitution for based induction and its two binders -/
open CategoryTheory Limits TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context.Family
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {Γ Δ : Cubes.{u}} (A : Family Γ) (a : A.Value)
    (M : Family (A.dependent a).total) (d : (M.pull (A.atRefl a)).Value) (f : Δ ⟶ Γ)

theorem endpoint :
    (A.dependent a).projection ≫ A.coord =
      (A.dependent a).coord ≫ Identity.eval A.d.p ≫ Identity.right A.d.p := by
  have w : (A.dependent a).coord ≫ Identity.eval A.d.p =
      (A.dependent a).projection ≫ (A.dependent a).name := (A.dependent a).square.w
  rw [← Category.assoc (A.dependent a).coord,w,Category.assoc,dep_right]

theorem basedLift_proj :
    A.basedLift a f ≫ (A.dependent a).projection =
      ((A.pull f).dependent (substitute a f)).projection ≫ A.lift f := by
  apply A.square.hom_ext
  · rw [Category.assoc,endpoint,basedLift_coord_assoc,Category.assoc,lift_coord]
    exact ((A.pull f).endpoint _).symm
  · rw [Category.assoc,Category.assoc,lift_projection,← Category.assoc _ (A.pull f).projection]
    exact A.basedLift_drop a f

theorem basedLift_top :
    IsPullback (A.basedLift a f) ((A.pull f).dependent (substitute a f)).projection
      (A.dependent a).projection (A.lift f) :=
  IsPullback.of_bot (A.basedLift_square a f) (A.basedLift_proj a f) (A.lift_square f)

private theorem same (B : Family Δ) (R : Rule B.d) (T : Display.{u}) (x y : B.total ⟶ T.V)
    (h : x = y) (u : ((mk T x).pull (B.start R)).Value)
    (v : ((mk T y).pull (B.start R)).Value) (e : u.val = v.val) :
    (B.eliminate R (mk T x) u).val = (B.eliminate R (mk T y) v).val := by
  subst y
  rw [Subtype.ext e]

theorem basedJ_pull :
    (A.pull f).basedJ (substitute a f) (M.pull (A.basedLift a f)) (A.basedCase a M d f) =
      substitute (A.basedJ a M d) (A.basedLift a f) := by
  let B := A.based a
  let R := A.d.constantPath
  let A' := A.pull f
  let a' := substitute a f
  have w : (A'.basedIso a').inv ≫ A.basedLift a f ≫ M.name =
      B.lift f ≫ (A.basedIso a).inv ≫ M.name := by
    unfold A' a' B
    rw [basedLift,Category.assoc,Category.assoc,Iso.inv_hom_id_assoc]
  have e : ((B.pull f).firstProjection R) ≫ f ≫ d.val =
      B.branchLift R f ≫ B.firstProjection R ≫ d.val :=
    (B.branchLift_fst_assoc R f d.val).symm
  have h := same (B.pull f) R M.d _ _ w
    (A'.genericCase a' (M.pull (A.basedLift a f)) (A.basedCase a M d f))
    (B.branchPull R (M.pull (A.basedIso a).inv) (A.genericCase a M d) f) e
  have k := h.trans (congrArg Subtype.val
    (B.eliminate_pull R (M.pull (A.basedIso a).inv) (A.genericCase a M d) f))
  apply Subtype.ext
  refine (congrArg ((A'.basedIso a').hom ≫ ·) k).trans ?_
  change (A'.basedIso a').hom ≫ B.lift f ≫ (A.basedResult a M d).val =
    A.basedLift a f ≫ (A.basedIso a).hom ≫ (A.basedResult a M d).val
  rw [basedLift,Category.assoc,Category.assoc,Iso.inv_hom_id_assoc]

theorem ind_pull (b : A.Value) (p : (A.identity a b).Value) :
    ((A.pull f).ind (substitute a f) (M.pull (A.basedLift a f)) (A.basedCase a M d f)
      (substitute b f) (A.pathChange a f b p)).val = f ≫ (A.ind a M d b p).val := by
  rw [ind,basedJ_pull]
  change (A.pull f).double _ _ _ ≫ A.basedLift a f ≫ (A.basedJ a M d).val =
      f ≫ A.double a b p ≫ (A.basedJ a M d).val
  rw [← Category.assoc,double_lift,Category.assoc]

end RSTT.Triangulated.Context.Family
