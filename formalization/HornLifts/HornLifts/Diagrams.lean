import HornLifts.Higher
import HigherToposTheory.Chapter2.SimplicialSubcategoryNerve
import HigherToposTheory.Chapter2.CartesianOvercategories
import HigherToposTheory.Chapter1.CoherentRealizationUniverseLift

/-! # When a coherent diagram lifts to the subcategory of families -/

open CategoryTheory Opposite SSet HigherToposTheory
open scoped Simplicial

universe u
noncomputable section
namespace RSTT.Grothendieck.HornLifts.Diagrams

set_option backward.isDefEq.respectTransparency false

section General

variable {C : SmallSimplicialCategory.{u}} {P : C → Prop}
  {R : ∀ x y : C, (x ⟶[SSet.{u}] y) _⦋0⦌ → Prop}
  (h : IsSimplicialSubcategoryData P R)

theorem lift_iff {K : SSet.{u}} (f : K ⟶ simplicialNerveFunctor.obj C) :
    (∃! g : K ⟶ simplicialNerveFunctor.obj h.simplicialSubcategory,
      g ≫ simplicialNerveFunctor.map h.simplicialSubcategoryInclusion = f) ↔
    (∀ k : K _⦋0⦌, P (coherentNerveVertexEquiv C (f.app _ k))) ∧
    (∀ e : Δ[1] ⟶ K, NerveEdgeSatisfies R (e ≫ f)) := by
  let j := simplicialNerveFunctor.map h.simplicialSubcategoryInclusion
  have w := h.simplicialSubcategoryNerveIso_hom_ι
  have m : Mono j := by
    unfold j
    rw [← w]
    infer_instance
  constructor
  · rintro ⟨g, rfl, _⟩
    have H : Subcomplex.range (g ≫ j) ≤ nerveSubcategory P R := by
      rw [← h.range_simplicialNerve_simplicialSubcategoryInclusion]
      rintro n _ ⟨x,rfl⟩
      exact ⟨g.app n x,rfl⟩
    constructor
    · intro k
      have hk := (H _ ⟨k, rfl⟩).1 (𝟙 _)
      simpa only [op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] using hk
    · intro e
      have he := (H _ ⟨SSet.yonedaEquiv e, rfl⟩).2 (𝟙 _)
      rw [op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply,
        ← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply] at he
      exact he
  · rintro ⟨hv, he⟩
    have H : Subcomplex.range f ≤ nerveSubcategory P R := by
      rintro n _ ⟨x,rfl⟩
      constructor
      · intro i
        have e : (simplicialNerveFunctor.obj C).map i.op (f.app n x) =
            f.app _ (K.map i.op x) := (ConcreteCategory.congr_hom (f.naturality i.op) x).symm
        rw [e]
        exact hv _
      · intro i
        have e : (simplicialNerveFunctor.obj C).map i.op (f.app n x) =
            f.app _ (K.map i.op x) := (ConcreteCategory.congr_hom (f.naturality i.op) x).symm
        rw [e,
          ← SSet.yonedaEquiv_symm_comp]
        exact he _
    let g := Subcomplex.lift f H ≫ h.simplicialSubcategoryNerveIso.inv
    have hg : g ≫ j = f := by
      unfold g j
      rw [← w, Category.assoc, Iso.inv_hom_id_assoc, Subcomplex.lift_ι]
    exact ⟨g, hg, fun l hl => (cancel_mono j).mp (hl.trans hg.symm)⟩

end General

open MarkedSSet

abbrev ambient (B : SSet.{u}) : SmallSimplicialCategory.{u+1} :=
  simplicialEnrichmentULift.{u,u+1} (MarkedSSetOver B)

variable {B : SSet.{u}}

section Ordinary
variable {C : Type (u+1)} [Category.{u} C] [EnrichedOrdinaryCategory SSet.{u} C]

def unpack {x y : C} (f : (SSet.uliftFunctor.{u+1,u}.obj (x ⟶[SSet.{u}] y)) _⦋0⦌) : x ⟶ y :=
  (eHomEquiv SSet.{u}).symm ((SSet.unitHomEquiv _).symm f.down)

open MonoidalCategory in
private theorem unit_comp {A D E : SSet.{u}} (m : A ⊗ D ⟶ E)
    (v : (SSet.uliftFunctor.{u+1,u}.obj A) _⦋0⦌)
    (w : (SSet.uliftFunctor.{u+1,u}.obj D) _⦋0⦌) :
    ((CategoryTheory.Functor.LaxMonoidal.μ SSet.uliftFunctor.{u+1,u} A D ≫
      SSet.uliftFunctor.{u+1,u}.map m).app (op ⦋0⦌) (v,w)).down =
    SSet.unitHomEquiv E ((λ_ (𝟙_ SSet.{u})).inv ≫
      ((SSet.unitHomEquiv A).symm v.down ⊗ₘ (SSet.unitHomEquiv D).symm w.down) ≫ m) := by
  rw [uliftFunctor_transport_comp_app]
  change m.app (op ⦋0⦌) (v.down,w.down) = m.app (op ⦋0⦌)
    (SSet.unitHomEquiv A ((SSet.unitHomEquiv A).symm v.down),
     SSet.unitHomEquiv D ((SSet.unitHomEquiv D).symm w.down))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]


open MonoidalCategory in
private theorem vertex_comp (C : Type (u+1)) [EnrichedCategory SSet.{u} C]
    (x y z : C) (f : (SSet.uliftFunctor.{u+1,u}.obj (x ⟶[SSet.{u}] y)) _⦋0⦌)
    (g : (SSet.uliftFunctor.{u+1,u}.obj (y ⟶[SSet.{u}] z)) _⦋0⦌) :
    (compVertex (C := simplicialEnrichmentULift.{u,u+1} C) (x := x) (y := y) (z := z) f g).down =
    SSet.unitHomEquiv (x ⟶[SSet.{u}] z) ((λ_ (𝟙_ SSet.{u})).inv ≫
      ((SSet.unitHomEquiv _).symm f.down ⊗ₘ (SSet.unitHomEquiv _).symm g.down) ≫ eComp SSet.{u} x y z) :=
  unit_comp (eComp SSet.{u} x y z) f g

theorem unpack_comp (x y z : C)
    (f : (SSet.uliftFunctor.{u+1,u}.obj (x ⟶[SSet.{u}] y)) _⦋0⦌)
    (g : (SSet.uliftFunctor.{u+1,u}.obj (y ⟶[SSet.{u}] z)) _⦋0⦌) :
    unpack (x := x) (y := z)
      (compVertex (C := simplicialEnrichmentULift.{u,u+1} C) (x := x) (y := y) (z := z) f g) =
    unpack (x := x) (y := y) f ≫ unpack (x := y) (y := z) g := by
  apply (eHomEquiv SSet.{u}).injective
  rw [unpack, Equiv.apply_symm_apply, eHomEquiv_comp,
    unpack, unpack, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply (SSet.unitHomEquiv _).injective
  rw [Equiv.apply_symm_apply]
  exact vertex_comp C x y z f g

end Ordinary

attribute [local instance] sharpSliceOrdinaryEnrichment

def raw {X Y : ambient B} (f : (X ⟶[SSet.{u+1}] Y) _⦋0⦌) :
    (show MarkedSSetOver B from X) ⟶ (show MarkedSSetOver B from Y) :=
  unpack (C := MarkedSSetOver B) (x := X) (y := Y) f

theorem raw_id (X : ambient B) : raw (idVertex X) = 𝟙 _ := by
  apply (eHomEquiv SSet.{u}).injective
  rw [raw, unpack, Equiv.apply_symm_apply, eHomEquiv_id]
  apply (SSet.unitHomEquiv _).injective
  rw [Equiv.apply_symm_apply]
  rfl

theorem raw_comp {X Y Z : ambient B} (f : (X ⟶[SSet.{u+1}] Y) _⦋0⦌)
    (g : (Y ⟶[SSet.{u+1}] Z) _⦋0⦌) : raw (compVertex f g) = raw f ≫ raw g :=
  unpack_comp (C := MarkedSSetOver B) X Y Z f g

abbrev asSlice (X : ambient B) : MarkedSSetOver B := X

/-- Mark exactly the Cartesian edges in individual fibers. -/
def Vertical (X : ambient B) : Prop :=
  IsCartesianFibration (asSlice X).hom.hom ∧
    ∀ e : Δ[1] ⟶ (asSlice X).left.obj, e ∈ (asSlice X).left.marked ↔
      IsCartesianEdge (asSlice X).hom.hom e ∧
      ∃ t : Δ[0] ⟶ B, e ≫ (asSlice X).hom.hom = stdSimplex.σ 0 ≫ t

def Carries (X Y : ambient B) (f : (X ⟶[SSet.{u+1}] Y) _⦋0⦌) : Prop :=
  ∀ e : Δ[1] ⟶ (asSlice X).left.obj, Local (asSlice X).hom.hom e →
    Local (asSlice Y).hom.hom (e ≫ (raw f).left.hom)

theorem closed (B : SSet.{u}) :
    IsSimplicialSubcategoryData (C := ambient B) Vertical Carries where
  id X _ e he := by
    rw [raw_id]
    change Local _ (e ≫ 𝟙 _)
    rwa [Category.comp_id]
  comp {X Y Z} _ _ _ f g hf hg e he := by
    rw [raw_comp]
    change Local _ (e ≫ (raw f).left.hom ≫ (raw g).left.hom)
    rw [← Category.assoc]
    exact hg _ (hf e he)

abbrev category (B : SSet.{u}) := (closed B).simplicialSubcategory
abbrev inclusion (B : SSet.{u}) : category B ⟶ ambient B :=
  (closed B).simplicialSubcategoryInclusion

/-- A coherent diagram in the large marked slice lifts uniquely if and
only if each object is vertically marked and each edge preserves the
local horn test. -/
theorem diagram_iff {K : SSet.{u+1}} (f : K ⟶ simplicialNerveFunctor.obj (ambient B)) :
    (∃! g : K ⟶ simplicialNerveFunctor.obj (category B),
      g ≫ simplicialNerveFunctor.map (inclusion B) = f) ↔
    (∀ k : K _⦋0⦌, Vertical (coherentNerveVertexEquiv _ (f.app _ k))) ∧
    (∀ e : Δ[1] ⟶ K, NerveEdgeSatisfies Carries (e ≫ f)) :=
  lift_iff (closed B) f

end RSTT.Grothendieck.HornLifts.Diagrams
