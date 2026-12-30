import SpaceBridge.Faithful

/-! The generic family detects equivalence of diagrams of space codes. -/
open CategoryTheory Limits Opposite SSet MorphismProperty
open LeanFormalizations.Quasicategories LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial
open HigherToposTheory

namespace RSTT.Simplicial.SpaceBridge
open Transfer Transfer.Reedy DirectedUniverse
universe u v
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000

open Transfer.Double Split.External.Native

variable {Γ : Double.{u+1}} (a b : Hom Γ Spaces.{u})

abbrev decoded (a : Hom Γ Spaces.{u}) := Over.mk (map (Inverse.proj a))

local instance preserves : PreservesLimits rowZero.{u} :=
  verticallyDiscreteAdjRowZero.rightAdjoint_preservesLimits

def asFiber (a : Hom Γ Spaces.{u}) :
    (Over.post rowZero).obj (decoded a) ≅ genericAt (rowZero.map (map a)) :=
  let h := (pull (Inverse.decode a)).map rowZero
  CategoryTheory.Over.isoMk h.isoPullback h.isoPullback_hom_snd

theorem liftBetween (h : IsReedyFibrant (obj Γ))
    (k : (Over.post rowZero).obj (decoded a) ⟶ (Over.post rowZero).obj (decoded b)) :
    ∃ f : decoded a ⟶ decoded b, (Over.post rowZero).map f = k := by
  let t := map (Inverse.decode b).tag
  let s := pull (Inverse.decode b)
  have hp := (test_iff _).mp (Inverse.pass a)
  have h₁ : (k.left ≫ rowZero.map t) ≫ family =
      rowZero.map ((decoded a).hom ≫ map b) := by
    have e : k.left ≫ rowZero.map (decoded b).hom = rowZero.map (decoded a).hom := k.w
    erw [Category.assoc,← Functor.map_comp,s.w,Functor.map_comp,← Category.assoc,e,
      Functor.map_comp]
    rfl
  obtain ⟨g,w,r⟩ := rowExtend (isReedyFibrant_of_isReedyFibration hp.1 h)
    generic_left Completeness.css.1 h₁
  let F : decoded a ⟶ decoded b :=
    CategoryTheory.Over.homMk (s.lift g _ w) (s.lift_snd _ _ _)
  refine ⟨F,Over.OverMorphism.ext ?_⟩
  apply (s.map rowZero).hom_ext
  · exact (rowZero.map_comp _ _).symm.trans ((congrArg rowZero.map (s.lift_fst g _ w)).trans r)
  · exact (Over.w ((Over.post rowZero).map F)).trans k.w.symm

/-- Reflection of equivalence for families over an arbitrary Reedy fibrant
parameter, including parameters with nonconstant vertical simplices. -/
theorem reflectCodes (h : IsReedyFibrant (obj Γ))
    (r : Rel (genericAt (rowZero.map (map a))) (genericAt (rowZero.map (map b)))) :
    AreHomotopic (rowZero.map (map a)) (rowZero.map (map b)) := by
  obtain ⟨k,hk⟩ := ((Rel.iso (asFiber a)).trans r).trans (.iso (asFiber b).symm)
  obtain ⟨f,rfl⟩ := liftBetween a b h k
  have p : IsReedyLeftFibration (decoded a).hom := (test_iff _).mp (Inverse.pass a)
  have q : IsReedyLeftFibration (decoded b).hom := (test_iff _).mp (Inverse.pass b)
  let g := Split.External.Native.read f.left
  have e : (Inverse.proj b).comp g = Inverse.proj a := by
    apply Hom.ext
    intro m n x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (NatTrans.congr_app f.w (op ⦋m⦌)) (op ⦋n⦌)) x
  have w : Split.Levelwise g := by
    intro d
    rw [show map g = f.left from read_map _]
    exact level f p q (zeroUniversal p q f hk) d.unop.len
  obtain ⟨d⟩ := Inverse.code_path g e w
  exact (verticalHomotopy d).symm

theorem reflectNative {B : BisimplicialSet.{u+1}} (h : IsReedyFibrant B)
    {f g : B ⟶ obj Spaces.{u}}
    (r : Rel (genericAt (rowZero.map f)) (genericAt (rowZero.map g))) :
    AreHomotopic (rowZero.map f) (rowZero.map g) := by
  obtain ⟨Y,rfl⟩ : ∃ Y : Double.{u+1}, obj Y = B := ⟨_,presented B⟩
  obtain ⟨i,rfl⟩ : ∃ i : Hom Y Spaces.{u}, map i = f := ⟨_,read_map f⟩
  obtain ⟨j,rfl⟩ : ∃ j : Hom Y Spaces.{u}, map j = g := ⟨_,read_map g⟩
  exact reflectCodes i j h r

theorem restrictName {T : SSet.{u+1}} (a : T ⟶ codes.{u}) :
    ∃ f : verticallyDiscrete.obj T ⟶ obj Spaces.{u}, rowZero.map f = a := by
  let D := verticallyDiscreteAdjRowZero.{u+1}
  let f := (D.homEquiv _ _).symm a
  have e : D.unit.app T ≫ rowZero.map f = a :=
    (D.homEquiv_unit _ _ f).symm.trans (Equiv.apply_symm_apply _ _)
  exact ⟨f,(Category.id_comp _).symm.trans e⟩

theorem diagramUnique {T : SSet.{u+1}} {f g : T ⟶ codes.{u}}
    (r : Rel (genericAt f) (genericAt g)) : AreHomotopic f g := by
  obtain ⟨a,rfl⟩ := restrictName f
  obtain ⟨b,rfl⟩ := restrictName g
  exact reflectNative (discreteRF T) r

theorem decode_encode : AreHomotopic (decodeSpaces.{u} ≫ encodeSpaces) (𝟙 _) := by
  apply AreHomotopic.symm
  apply diagramUnique
  exact ((Rel.iso (Over.pullbackId.app _)).trans genericFamilyComparison).trans
    (.iso (encodeAt decodeSpaces))

/-- The two concrete ∞-functors are inverse up to coherent equivalence. -/
theorem spacesEquivalence : categoricalEquivalences decodeSpaces.{u} :=
  (categoricalEquivalences_iff_exists_inverse _).mpr ⟨encodeSpaces,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).mp decode_encode,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).mp encode_decode⟩

end
end RSTT.Simplicial.SpaceBridge
