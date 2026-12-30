import CategoryUniverse.Interval
import HigherToposTheory.Chapter2.PathSpaceTruncation

/-! Identification on all simplicial parameters by the cylinder adjunction. -/
open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial
namespace RSTT.CategoryUniverse
open Simplicial.Transfer Simplicial.Transfer.Double Simplicial.Transfer.Reedy
open Simplicial.Split Simplicial.Families Simplicial.DirectedUniverse.Modal.Resolved
open World World.Categories Simplicial.DirectedUniverse.Modal.OpenCodes.Geometry
open RSTT.RezkComparison RSTT.Simplicial.Split.Classified
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 185000
set_option maxRecDepth 5100
open Simplicial.Transfer.Geometric Simplicial.Families.Covariant Simplicial.DirectedUniverse
open Simplicial.SpaceBridge.Transport
open Simplicial.SpaceBridge
namespace Interval
variable {K : SSet.{u+1}} {X : Double.{u+1}}

theorem detect {s t : Hom (context K) (Double.power intervalObject X)}
    (h : prism (Double.uncurry s) = prism (Double.uncurry t)) : s = t := by
  suffices Double.uncurry s = Double.uncurry t by
    simpa only [Double.curry_uncurry] using congrArg Double.curry this
  apply Hom.ext
  rintro m n ⟨z,i⟩
  let j : Simplicial.Transfer.Arrow n 0 := constAt 0
  have e : (context K).pull (.id m) j z = z := ConcreteCategory.congr_hom (K.map_id _) _
  have E : (Double.prod (context K) intervalObject).pull (.id m) j (z,i) = (z,i) :=
    Prod.ext e rfl
  let w : (K ⊗ Δ[1]) _⦋m⦌ := (z, Reedy.encode i)
  have q := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋m⦌)) w
  change @(Double.uncurry s).app m 0 (z,Reedy.decode (Reedy.encode i)) =
    @(Double.uncurry t).app m 0 (z,Reedy.decode (Reedy.encode i)) at q
  change @(Double.uncurry s).app m 0 (z,i) = @(Double.uncurry t).app m 0 (z,i) at q
  rw [← E,Hom.nat,Hom.nat,q]

variable (a b : Val category.{u})

abbrev arrows := rowZero.obj (Reedy.obj (fixed a b).total)

theorem constant : Transport.row (a.map.comp (terminalMap (context K))) ≫
    (Categories.row catInfinity).hom = SSet.const (vertexOf a) := by
  let v : (rowZero.obj (Reedy.obj Categories.codes.{u})) _⦋0⦌ :=
    @a.map.app 0 0 ⟨()⟩
  have h : Transport.row (a.map.comp (terminalMap (context K))) = SSet.const v := by
    ext m z
    exact a.map.nat (constAt 0) (.id 0) ⟨()⟩
  rw [h,SSet.const_comp]
  rfl

def cylinder (s : Hom (context K) (fixed a b).total) : Δ[1] ⊗ K ⟶ catInfinity.{u} :=
  (β_ _ _).hom ≫ prism (Double.uncurry (((Sec.var pi (pair a.map b.map)).map).comp s)) ≫
    (Categories.row catInfinity).hom

theorem starts (s : Hom (context K) (fixed a b).total) :
    leftCylinderEndpoint 0 K ≫ cylinder a b s = SSet.const (vertexOf a) := by
  have e : (atEnd _ 0).comp ((Sec.var pi (pair a.map b.map)).map.comp s) =
      a.map.comp (terminalMap (context K)) := Hom.ext fun z => congrArg Prod.fst (s.app z).property
  exact (congrArg (fun t => Transport.row t ≫ (Categories.row catInfinity).hom) e).trans (constant a)

theorem ends (s : Hom (context K) (fixed a b).total) :
    leftCylinderEndpoint 1 K ≫ cylinder a b s = SSet.const (vertexOf b) := by
  have e : (atEnd _ 1).comp ((Sec.var pi (pair a.map b.map)).map.comp s) =
      b.map.comp (terminalMap (context K)) := Hom.ext fun z => congrArg Prod.snd (s.app z).property
  exact (congrArg (fun t => Transport.row t ≫ (Categories.row catInfinity).hom) e).trans (constant b)


def view (s : Hom (context K) (fixed a b).total) :
    K ⟶ cylinderMappingFiber (vertexOf a) (vertexOf b) :=
  (cylinderMappingFiberHomEquiv _ _).symm
    ⟨cylinder a b s,starts a b s,ends a b s⟩

theorem injective : Function.Injective (view (K:=K) a b) := by
  intro s t h
  have e : cylinder a b s = cylinder a b t :=
    congrArg Subtype.val ((cylinderMappingFiberHomEquiv _ _).symm.injective h)
  unfold cylinder at e
  have q := detect ((cancel_mono (Categories.row catInfinity).hom).mp
    ((cancel_epi (β_ Δ[1] K).hom).mp e))
  exact Hom.ext fun z => Subtype.ext (Prod.ext (Subsingleton.elim (α := ULift Unit) _ _) (Hom.at q z))

theorem surjective : Function.Surjective (view (K:=K) a b) := by
  intro f
  let r := cylinderMappingFiberHomEquiv _ _ f
  obtain ⟨s,h⟩ := liftPrism ((β_ Δ[1] K).inv ≫ r.val ≫ (Categories.row catInfinity).inv)
  have e : (β_ Δ[1] K).hom ≫ prism (Double.uncurry s) ≫
      (Categories.row catInfinity).hom = r.val := by
    rw [h,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id,Iso.hom_inv_id_assoc]
  have h₀ : (atEnd _ 0).comp s = a.map.comp (terminalMap (context K)) := by
    apply Transport.faithful
    apply (cancel_mono (Categories.row catInfinity).hom).mp
    rw [constant]
    exact (congrArg (fun j => leftCylinderEndpoint 0 K ≫ j) e).trans r.property.1
  have h₁ : (atEnd _ 1).comp s = b.map.comp (terminalMap (context K)) := by
    apply Transport.faithful
    apply (cancel_mono (Categories.row catInfinity).hom).mp
    rw [constant]
    exact (congrArg (fun j => leftCylinderEndpoint 1 K ≫ j) e).trans r.property.2
  let z : Hom (context K) (fixed a b).total :=
    Sec.extend (terminalMap _) ⟨s,Hom.ext fun x => Prod.ext (Hom.at h₀ x) (Hom.at h₁ x)⟩
  refine ⟨z,?_⟩
  apply (cylinderMappingFiberHomEquiv _ _).injective
  rw [view,Equiv.apply_symm_apply]
  exact Subtype.ext e


def readRow : (K ⟶ arrows a b) ≃ (K ⟶ cylinderMappingFiber (vertexOf a) (vertexOf b)) :=
  (Equiv.ofBijective Transport.row
    (show Function.Bijective (Transport.row (K:=K) (X:=(fixed a b).total)) from
      ⟨fun _ _ => Transport.faithful, liftRow⟩)).symm.trans
  (Equiv.ofBijective _ ⟨injective a b, surjective a b⟩)

theorem read_row (s : Hom (context K) (fixed a b).total) :
    readRow a b (Transport.row s) = view a b s := by
  let e := Equiv.ofBijective Transport.row
    (show Function.Bijective (Transport.row (K:=K) (X:=(fixed a b).total)) from
      ⟨fun _ _ => Transport.faithful, liftRow⟩)
  exact congrArg (view a b) (e.symm_apply_apply s)

theorem natural {T : SSet.{u+1}} (j : T ⟶ K) (f : K ⟶ arrows a b) :
    readRow a b (j ≫ f) = j ≫ readRow a b f := by
  obtain ⟨s,rfl⟩ := liftRow (X := (fixed a b).total) f
  let i : Hom (context T) (context K) :=
    ⟨fun {m _} x => j.app (op ⦋m⦌) x,fun p _ x =>
      ConcreteCategory.congr_hom (j.naturality (write p).op) x⟩
  change readRow a b (Transport.row (s.comp i)) = _
  rw [read_row,read_row]
  apply (cylinderMappingFiberHomEquiv _ _).injective
  apply Subtype.ext
  rw [cylinderMappingFiberHomEquiv_naturality,view,view,Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  rfl

def comparison : arrows a b ≅ cylinderMappingFiber (vertexOf a) (vertexOf b) where
  hom := readRow a b (𝟙 _)
  inv := (readRow a b).symm (𝟙 _)
  hom_inv_id := by
    apply (readRow a b).injective
    rw [natural,Equiv.apply_symm_apply,Category.comp_id]
  inv_hom_id := by
    rw [← natural,Category.comp_id,Equiv.apply_symm_apply]


/-- Directed univalence with the *interpreted fixed-endpoint type* as target. -/
def internal : (SSet.uliftFunctor.{u+1,u}).obj (flatFunctions a b) ⟶ arrows a b :=
  glue a b ≫ rightMappingSpaceToCylinderMappingFiber (vertexOf a) (vertexOf b) ≫
    (comparison a b).inv

theorem univalent : simplicialGeometricWeakEquivalences (internal a b) :=
  simplicialGeometricWeakEquivalences.comp_mem _ _ (directed_univalence a b)
    (simplicialGeometricWeakEquivalences.comp_mem _ _
      (rightMappingSpaceToCylinderMappingFiber_geometricWeakEquivalence _ _)
      (simplicialGeometricWeakEquivalences.of_isIso _))

end Interval
end
end RSTT.CategoryUniverse
