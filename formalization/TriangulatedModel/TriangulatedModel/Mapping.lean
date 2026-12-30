import TriangulatedModel.Detection

/-!
# Internal homs and flat mapping spaces

Uncurrying transports the cartesian closed structure on the presheaf
category. The flat mapping space is evaluation of this internal hom at
the zero cube. Its parameters are arbitrary simplicial sets.
-/
open CategoryTheory Opposite Limits
open TinyInterval.Derived
open scoped Simplicial

noncomputable section
namespace RSTT.Triangulated

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

open MonoidalCategory MonoidalClosed

abbrev Raw := (Shapeᵒᵖ × SimplexCategoryᵒᵖ) ⥤ Type u
abbrev uncurryEquiv : Cubes.{u} ≌ Raw.{u} := Functor.currying

variable (X Y : Cubes.{u})

private def tensorUncurry :
    uncurryEquiv.functor ⋙ tensorLeft (uncurryEquiv.functor.obj X) ≅
    tensorLeft X ⋙ uncurryEquiv.functor := Iso.refl _

@[instance_reducible] def closed : Closed X where
  rightAdj := uncurryEquiv.functor ⋙ ihom (uncurryEquiv.functor.obj X) ⋙ uncurryEquiv.inverse
  adj := (((uncurryEquiv.toAdjunction.comp
    (ihom.adjunction (uncurryEquiv.functor.obj X))).ofNatIsoLeft (tensorUncurry X)).comp
      uncurryEquiv.symm.toAdjunction).ofNatIsoLeft
        (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ uncurryEquiv.unitIso.symm ≪≫
          Functor.rightUnitor _)

scoped instance cubicalClosed : MonoidalClosed Cubes.{u} := by
  exact ⟨closed⟩

abbrev mapping : Cubes.{u} ⥤ SSet.{u} := ihom X ⋙ point
abbrev parameter : SSet.{u} ⥤ Cubes.{u} := constant ⋙ tensorLeft X

def parameters : parameter X ⊣ mapping X := constantPoint.comp (ihom.adjunction X)

/-- A family of maps parametrized by any vertical simplicial set. -/
def family (K : SSet.{u}) :
    (X ⊗ constant.obj K ⟶ Y) ≃ (K ⟶ (mapping X).obj Y) :=
  (parameters X).homEquiv _ _

/-- LICS Axiom 8 on all mapping simplicial sets at once. -/
def transpose (n : ℕ) :
    Tiny.R n ⋙ mapping X ≅ mapping ((Tiny.P n).obj X) :=
  ((parameters X).comp (Tiny.adj n)).rightAdjointUniq (parameters ((Tiny.P n).obj X))

theorem compare_right {C D : Type*} [Category* C] [Category* D]
    {F : C ⥤ D} {G H : D ⥤ C} (A : F ⊣ G) (B : F ⊣ H)
    {K : C} {Y : D} (f : F.obj K ⟶ Y) :
    A.homEquiv K Y f ≫ (A.rightAdjointUniq B).hom.app Y = B.homEquiv K Y f := by
  apply (B.homEquiv _ _).symm.injective
  rw [Equiv.symm_apply_apply, Adjunction.homEquiv_naturality_left_symm,
    Adjunction.homEquiv_symm_rightAdjointUniq_hom_app, ← A.homEquiv_counit]
  exact Equiv.symm_apply_apply _ _

theorem transpose_counit (n : ℕ) {K : SSet.{u}}
    (f : X ⊗ constant.obj K ⟶ (Tiny.R n).obj Y) :
    family X _ K f ≫ (transpose X n).hom.app Y =
      family ((Tiny.P n).obj X) Y K ((Tiny.P n).map f ≫ (Tiny.adj n).counit.app Y) := by
  let A := (parameters X).comp (Tiny.adj n)
  let B := parameters ((Tiny.P n).obj X)
  let g := ((Tiny.adj n).homEquiv _ Y).symm f
  have h : A.homEquiv K Y g = family X _ K f := by
    unfold A g
    rw [Adjunction.comp_homEquiv]
    exact congrArg (family X _ K) (((Tiny.adj n).homEquiv _ Y).apply_symm_apply f)
  rw [← h]
  refine (compare_right A B g).trans ?_
  exact congrArg (family ((Tiny.P n).obj X) Y K) ((Tiny.adj n).homEquiv_counit _ _ f)

end RSTT.Triangulated
