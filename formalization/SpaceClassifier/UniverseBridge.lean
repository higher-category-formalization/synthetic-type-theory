import Reedy.Rectangle
import Reedy.Display
import InternalUniverse

/-!
# Small displays and the two Reedy lifting classes

The uncurried exterior pushout product of two simplex subcomplexes is
their union in the product of simplices. Use this at a vertical horn,
then compare the classifiers of the presheaf experiment with HCFP.
-/

open CategoryTheory Limits Opposite
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces

namespace RSTT.Simplicial.Transfer.Reedy
open Double Families.Universe
universe u v

namespace Exterior

/-- The union of the horizontal and vertical parts at one bidegree. -/
private theorem union_square {X Y : Type u} (A : Set X) (B : Set Y) :
    IsPushout
      (C := Type u) (Z := (↥A × ↥B)) (X := (X × ↥B)) (Y := (↥A × Y))
      (P := {z : X × Y // z.1 ∈ A ∨ z.2 ∈ B})
      (TypeCat.ofHom (fun z => (z.1.val,z.2)))
      (TypeCat.ofHom (fun z => (z.1,z.2.val)))
      (TypeCat.ofHom (fun z => ⟨(z.1,z.2.val),Or.inr z.2.property⟩))
      (TypeCat.ofHom (fun z => ⟨(z.1.val,z.2),Or.inl z.1.property⟩)) := by
  let R := {z : X × Y // z.1 ∈ A ∨ z.2 ∈ B}
  let right : X × ↥B ⟶ R := TypeCat.ofHom fun z => ⟨(z.1,z.2.val),Or.inr z.2.property⟩
  have : Mono right := by
    apply (mono_iff_injective _).mpr
    intro z z' e
    exact Prod.ext (congrArg (fun q => q.val.1) e)
      (Subtype.ext (congrArg (fun q => q.val.2) e))
  apply Types.isPushout_of_isPullback_of_mono' (r := right)
  · apply (Types.isPullback_iff _ _ _ _).mpr
    refine ⟨rfl,fun _ _ h => Prod.ext
      (congrArg (@Prod.fst ↥A Y) h.2) (congrArg (@Prod.snd X ↥B) h.1),?_⟩
    intro z w e
    exact ⟨(w.1,z.2),Prod.ext (congrArg (fun q => q.val.1) e).symm rfl,
      Prod.ext rfl (congrArg (fun q => q.val.2) e)⟩
  · apply Set.eq_univ_of_forall
    intro z
    exact z.property.elim
      (fun h => Or.inr ⟨(⟨_,h⟩,z.val.2),rfl⟩) (fun h => Or.inl ⟨(z.val.1,⟨_,h⟩),rfl⟩)
  · intro z z' _ _ e
    exact Prod.ext (Subtype.ext (congrArg (fun q => q.val.1) e))
      (congrArg (fun q => q.val.2) e)

variable {m n : ℕ} (A : (Δ[m] : SSet.{u}).Subcomplex) (B : (Δ[n] : SSet.{u}).Subcomplex)

def union : Subfunctor (exteriorStdPresheaf.{u} m n) where
  obj d := {z | z.1 ∈ A.obj d.1 ∨ z.2 ∈ B.obj d.2}
  map f := fun _ h => h.imp (fun x => A.map f.1 x) (fun x => B.map f.2 x)

def vert : Functor.uncurry.obj ((simplicialSpaceExternalProduct.obj Δ[m]).obj B.toSSet) ⟶
    (union A B).toFunctor where
  app _ := TypeCat.ofHom fun z => ⟨(z.1,z.2.val),Or.inr z.2.property⟩
  naturality _ _ _ := rfl

def hor : Functor.uncurry.obj ((simplicialSpaceExternalProduct.obj A.toSSet).obj Δ[n]) ⟶
    (union A B).toFunctor where
  app _ := TypeCat.ofHom fun z => ⟨(z.1.val,z.2),Or.inl z.1.property⟩
  naturality _ _ _ := rfl

theorem pushout :
    IsPushout (Functor.uncurry.map ((simplicialSpaceExternalProduct.map A.ι).app B.toSSet))
      (Functor.uncurry.map ((simplicialSpaceExternalProduct.obj A.toSSet).map B.ι))
      (vert A B) (hor A B) := by
  apply IsPushout.of_forall_isPushout_app
  intro d
  exact union_square (A.obj d.1) (B.obj d.2)

noncomputable abbrev pp :=
  Functor.PushoutObjObj.ofHasPushout simplicialSpaceExternalProduct A.ι B.ι

noncomputable def comparison :
    CategoryTheory.Arrow.mk (Functor.uncurry.map (pp A B).ι) ≅
      CategoryTheory.Arrow.mk (union A B).ι := by
  let e : BisimplicialSet.{u} ≌ Diagram.{u} := Functor.currying
  have h := (pp A B).isPushout.map e.functor
  refine CategoryTheory.Arrow.isoMk (h.isoIsPushout _ _ (pushout A B))
    (CategoryTheory.Iso.refl _) ?_
  change (h.isoIsPushout _ _ (pushout A B)).hom ≫ (union A B).ι = e.functor.map (pp A B).ι ≫ 𝟙 _
  rw [Category.comp_id]
  apply h.hom_ext
  · erw [← Category.assoc, IsPushout.inl_isoIsPushout_hom, ← e.functor.map_comp, (pp A B).inl_ι]
    rfl
  · erw [← Category.assoc, IsPushout.inr_isoIsPushout_hom, ← e.functor.map_comp, (pp A B).inr_ι]
    rfl

end Exterior

theorem horn {k n : ℕ} (j : Fin (n + 2)) (x : (Δ[n + 1] : SSet.{u}) _⦋k⦌) :
    x ∈ (SSet.horn (n + 1) j).obj _ ↔ (Weighted.hornPart j).test (decode x) := by
  rw [SSet.mem_horn_iff_notMem_range]
  simp only [Set.mem_range, not_exists, exists_prop]
  rfl

abbrev exteriorHorn (m n : ℕ) (j : Fin (n + 2)) :=
  Exterior.union (SSet.boundary.{u} m) (SSet.horn.{u} (n + 1) j)

def hornWallIso (m n : ℕ) (j : Fin (n + 2)) : Double.Equiv (hornWall m n j)
    (forget (exteriorHorn.{u} m n j).toFunctor) where
  hom := {
    app z := ⟨(encode z.val.1,encode z.val.2),z.property.imp (boundary _).mpr (horn j _).mpr⟩
    nat _ _ _ := rfl }
  inv := {
    app z := ⟨(decode z.val.1,decode z.val.2),Or.imp (boundary _).mp (horn j _).mp z.property⟩
    nat _ _ _ := rfl }
  left _ := rfl
  right z := Subtype.ext (Prod.ext (encode_decode z.val.1) (encode_decode z.val.2))

def hornComparison (m n : ℕ) (j : Fin (n + 2)) :
    Comparison (hornMap m n j) (raw (exteriorHorn.{u} m n j).ι) :=
  ⟨hornWallIso m n j, rect m (n+1), fun _ => rfl⟩

variable {X Y : Double.{u}}

theorem hornLifts (p : Hom X Y) (m n : ℕ) (j : Fin (n + 2)) :
    Lifts (hornMap m n j) p ↔
      Lifts (raw (Functor.uncurry.map
        (Exterior.pp (SSet.boundary.{u} m) (SSet.horn (n + 1) j)).ι)) p := by
  have h : Lifts (hornMap m n j) p ↔ Lifts (raw (exteriorHorn.{u} m n j).ι) p :=
    ⟨changeSource (hornComparison m n j) p, changeSource (hornComparison m n j).symm p⟩
  rw [h, lifts, lifts]
  exact (HasLiftingProperty.iff_of_arrow_iso_left
    (Exterior.comparison (SSet.boundary m) (SSet.horn (n + 1) j)) (nat p)).symm

theorem hornTest (p : Hom X Y) :
    HornTest p ↔ IsReedyFibration (map p) := by
  rw [fibration]
  constructor
  · rintro h _ _ _ ⟨⟨m,n,j⟩⟩
    exact (hornLifts p m n j).mp (h m n j)
  · intro h m n j
    exact (hornLifts p m n j).mpr
      (h _ (MorphismProperty.ofHoms.mk (⟨m,n,j⟩ : ℕ × (k : ℕ) × Fin (k + 2))))

theorem smallReedy (p : Hom X Y) :
    Nonempty (Classification p (Tests.family.{v} horns)) ↔
      Nonempty (Presentation.{v} p) ∧ IsReedyFibration (map p) :=
  (horn_classifier p).trans (and_congr_right fun _ => hornTest p)

theorem smallTrivial (p : Hom X Y) :
    Nonempty (Classification p (Tests.family.{v} walls)) ↔
      Nonempty (Presentation.{v} p) ∧ IsReedyTrivialFibration (map p) :=
  (wall_classifier p).trans (and_congr_right fun _ => rectangleTest p)

theorem genericReedy : IsReedyFibration (map (Tests.family.{u} horns)) :=
  (hornTest _).mp horn_generic

theorem genericTrivial : IsReedyTrivialFibration (map (Tests.family.{u} walls)) :=
  (rectangleTest _).mp wall_generic

/-- The same universe of small Reedy displays is closed under extension
along any RSTT shape inclusion, with its split boundary and beta/eta data. -/
noncomputable def universeExtension {I : Cube sig} {D F : Shape I}
    (i : Shape.Inclusion theory D F) :
    Closure (horizontal (inclusion i)) (Tests.family.{u} horns) (Tests.family.{u} horns) :=
  horn_closed _ fun p hp => (hornTest _).mpr (shape_fibration i p ((hornTest p).mp hp))

end RSTT.Simplicial.Transfer.Reedy
