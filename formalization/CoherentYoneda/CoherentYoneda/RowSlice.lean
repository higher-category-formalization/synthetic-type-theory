import CoherentYoneda.Representing

/-! Double opposite and universe lift on entire representables. -/
open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial

namespace RSTT.YonedaBridge
open Simplicial.SpaceBridge
open Simplicial.Split Simplicial.Split.Representable
noncomputable section
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
namespace Slice
open SSet
variable {D E X : SSet.{u}}

theorem restriction (k : D ⟶ E) [IsIso k] (p : E ⟶ X) : IsIso (joinExtensionsRestrict k p) := by
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  have i := isIso_leftJoinExtensionsRestrict (SSet.opFunctor.map k) (SSet.opFunctor.map p)
  have j := IsIso.of_isIso_fac_right (joinExtensionsOpIso_restrict k p)
  exact isIso_of_reflects_iso _ SSet.opFunctor

abbrev pin (x : X _⦋0⦌) := (SSet.const x : Δ[0] ⟶ _)
abbrev flip (x : X _⦋0⦌) := SSet.opObjEquiv.symm x

theorem opOver (x : X _⦋0⦌) :
    ∃ i : (joinExtensions (pin x)).op ≅ leftJoinExtensions (pin (flip x)),
      i.hom ≫ leftJoinExtensionsProjection (pin (flip x)) = SSet.opFunctor.map (joinExtensionsProjection (pin x)) := by
  let k := (SSet.stdSimplex.opIso.{u} ⦋0⦌).inv
  let p := SSet.opFunctor.map (pin x)
  have h : k ≫ p = pin (flip x) := SSet.yonedaEquiv.injective rfl
  rw [← h]
  let := isIso_leftJoinExtensionsRestrict k p
  refine ⟨joinExtensionsOpIso (pin x) ≪≫ asIso (leftJoinExtensionsRestrict k p),?_⟩
  rw [Iso.trans_hom,asIso_hom, Category.assoc,leftJoinExtensionsRestrict_projection,joinExtensionsOpIso_projection]

theorem opUnder (x : X _⦋0⦌) :
    ∃ i : (leftJoinExtensions (pin x)).op ≅ joinExtensions (pin (flip x)),
      i.hom ≫ joinExtensionsProjection (pin (flip x)) = SSet.opFunctor.map (leftJoinExtensionsProjection (pin x)) := by
  let k := (SSet.stdSimplex.opIso.{u} ⦋0⦌).inv
  let p := SSet.opFunctor.map (pin x)
  have h : k ≫ p = pin (flip x) := SSet.yonedaEquiv.injective rfl
  rw [← h]
  let := restriction k p
  refine ⟨leftJoinExtensionsOpIso (pin x) ≪≫ asIso (joinExtensionsRestrict k p),?_⟩
  rw [Iso.trans_hom,asIso_hom, Category.assoc,joinExtensionsRestrict_projection,leftJoinExtensionsOpIso_projection]
abbrev base (X : SSet.{u}) := U.mapIso (SSet.opFunctorCompOpFunctorIso.app X).symm

theorem twice (x : X _⦋0⦌) :
    ∃ i : U.obj (joinExtensions (pin x)) ≅ printedYonedaStrictSlice (flip x),
      i.hom ≫ printedYonedaStrictProjection (flip x) =
        U.map (joinExtensionsProjection (pin x)) ≫ (base X).hom := by
  obtain ⟨i,e⟩ := opOver x
  let j := uliftPointOvercategoryIso.{u,u+1} (flip x)
  let p := pin (X := U.obj X.op) (ULift.up (flip x))
  let f := (U.mapIso i ≪≫ j)
  have f₁ : f.hom ≫ leftJoinExtensionsProjection p =
      U.map (SSet.opFunctor.map (joinExtensionsProjection (pin x))) := by
    rw [Iso.trans_hom,Category.assoc]
    dsimp only [p,pin,j]
    rw [uliftPointOvercategoryIso_projection,Functor.mapIso_hom,← Functor.map_comp,e]
  obtain ⟨k,b⟩ := opUnder (X := U.obj X.op) (ULift.up (flip x))
  let g := (SSet.opFunctorCompOpFunctorIso.app (U.obj (joinExtensions (pin x)))).symm
  let l := simplicialUndercategoryIsoShared (pin (printedYonedaEvaluationVertex (flip x)))
  refine ⟨g ≪≫ SSet.opFunctor.mapIso f ≪≫ k ≪≫ l.symm,?_⟩
  have d : l.inv ≫ printedYonedaStrictProjection (flip x) =
      joinExtensionsProjection (pin (flip (X := U.obj X.op) (ULift.up (flip x)))) := by
    rw [printedYonedaStrictProjection,← simplicialUndercategoryIsoShared_projection]
    exact l.inv_hom_id_assoc _
  rw [Iso.trans_hom,Iso.trans_hom,Iso.trans_hom,Iso.symm_hom l,
    Category.assoc,Category.assoc,Category.assoc,d,b,Functor.mapIso_hom,← Functor.map_comp,f₁]
  exact (SSet.opFunctorCompOpFunctorIso.inv.naturality (U.map (joinExtensionsProjection (pin x)))).symm

theorem css {B : BisimplicialSet.{u}} (a : Vertex B) :
    ∃ i : U.obj (rowZero.obj (R a)) ≅ printedYonedaStrictSlice (Pair.opVertex a),
      i.hom ≫ printedYonedaStrictProjection (Pair.opVertex a) =
        U.map (rowZero.map (rep a)) ≫ (base (Pair.Q B)).hom := by
  obtain ⟨i,h⟩ := twice (X := Pair.Q B) (source a)
  refine ⟨U.mapIso (rowIso a) ≪≫ i,?_⟩
  rw [Iso.trans_hom,Category.assoc,h,Functor.mapIso_hom,← U.map_comp_assoc]
  exact congrArg (fun f => U.map f ≫ (base (Pair.Q B)).hom) (row_proj a)

end Slice

end
end RSTT.YonedaBridge
