import TriangulatedModel.PathContext

/-!
# Paths with a prescribed first endpoint

The motive for based induction sees two variables, an endpoint y and
a path from x to y. The endpoint x may depend on the entire context.
The telescope is identified with the fiber of the source map of the
path object. Its reflexivity substitution is the actual double pair.
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
attribute [local instance] kanQuillenModelCategory

namespace Display
variable (D : Display.{u})

def based : Display.{u} where
  V := D.E
  E := Identity.Path D.p
  p := Contracts.src D.p
  fib := ((mem_trivialFibrations_iff _).mp (Contracts.src_trivial D.p)).1

def constantPath : Rule D.based where
  E := D.E
  p := 𝟙 D.E
  fib := by infer_instance
  i := Identity.refl D.p
  over := by
    change Identity.refl D.p ≫ Identity.eval D.p ≫ Identity.left D.p = _
    rw [← Category.assoc,Identity.refl_over,Identity.diagonal_left]
  acyclic := Identity.refl_trivial D.p

end Display
namespace Family

variable {Γ Δ : Cubes.{u}} (A : Family Γ) (a : A.Value)
abbrev based : Family Γ := ⟨A.d.based,a.val⟩
abbrev dependent := A.again.identity (substitute a A.projection) A.var
abbrev drop := (A.dependent a).projection ≫ A.projection

theorem dep_left : (A.dependent a).name ≫ Identity.left A.d.p = A.projection ≫ a.val :=
  pullback.lift_fst _ _ _
theorem dep_right : (A.dependent a).name ≫ Identity.right A.d.p = A.coord :=
  pullback.lift_snd _ _ _

theorem dep_boundary :
    IsPullback (A.dependent a).name A.projection (Identity.left A.d.p) a.val := by
  refine IsPullback.of_right ?_ (A.dep_left a) (IsPullback.of_hasPullback A.d.p A.d.p).flip
  change IsPullback ((A.dependent a).name ≫ Identity.right A.d.p) _ _ _
  rw [dep_right,a.2]
  exact A.square

theorem dep_square :
    IsPullback (A.dependent a).coord (A.drop a) A.d.based.p a.val :=
  (A.dependent a).square.paste_vert (A.dep_boundary a)

def basedIso : (A.dependent a).total ≅ (A.based a).total :=
  (A.dep_square a).flip.isoPullback

@[reassoc] theorem basedIso_proj : (A.basedIso a).hom ≫ (A.based a).projection = A.drop a :=
  (A.dep_square a).flip.isoPullback_hom_fst
@[reassoc] theorem basedIso_coord :
    (A.basedIso a).hom ≫ (A.based a).coord = (A.dependent a).coord :=
  (A.dep_square a).flip.isoPullback_hom_snd

variable (b : A.Value) (p : (A.identity a b).Value)

theorem dep_graph : (A.dependent a).pull (A.graph b) = A.identity a b := by
  apply congrArg (Family.mk A.d.identity)
  apply pullback.hom_ext (f := A.d.p) (g := A.d.p)
  · change (A.graph b ≫ (A.dependent a).name) ≫ Identity.left A.d.p = _ ≫ _
    rw [Category.assoc,dep_left,graph_projection_assoc]
    exact (pullback.lift_fst _ _ _).symm
  · change (A.graph b ≫ (A.dependent a).name) ≫ Identity.right A.d.p = _ ≫ _
    rw [Category.assoc,dep_right,graph_coord]
    exact (pullback.lift_snd _ _ _).symm

def proofValue : ((A.dependent a).pull (A.graph b)).Value :=
  ⟨p.val,by
    change _ ≫ (A.identity a b).d.p = _
    rw [p.2]
    exact (eq_of_heq (Family.mk.inj (A.dep_graph a b)).2).symm⟩

def double : Γ ⟶ (A.dependent a).total :=
  (A.dependent a).pair (A.graph b) (A.proofValue a b p)

@[reassoc] theorem double_proj :
    A.double a b p ≫ (A.dependent a).projection = A.graph b :=
  (A.dependent a).pair_projection _ _

@[reassoc] theorem double_coord :
    A.double a b p ≫ (A.dependent a).coord = p.val :=
  (A.dependent a).pair_coord _ _

@[reassoc] theorem double_drop : A.double a b p ≫ A.drop a = 𝟙 Γ := by
  rw [drop,double_proj_assoc,graph_projection]

abbrev atRefl := A.double a a (A.refl a)

@[reassoc] theorem constantPath :
    (A.based a).start A.d.constantPath ≫ (A.basedIso a).inv =
      (A.based a).firstProjection A.d.constantPath ≫ A.atRefl a := by
  apply (cancel_mono (A.basedIso a).hom).mp
  rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  apply (A.based a).square.hom_ext
  · rw [start_snd,Category.assoc,Category.assoc,basedIso_coord,atRefl,double_coord]
    have e : (A.based a).firstProjection A.d.constantPath ≫ a.val =
        (A.based a).secondProjection A.d.constantPath :=
      pullback.condition.trans (Category.comp_id _)
    rw [← e,Category.assoc]
    rfl
  · rw [start_fst,Category.assoc,Category.assoc,basedIso_proj,atRefl,double_drop,
      Category.comp_id]

end Family
end RSTT.Triangulated.Context
