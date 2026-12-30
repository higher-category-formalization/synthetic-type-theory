import UniverseExtension.Classifier
import ReedyModel.Parameter.Covariance

/-!
# A small left-fibration classifier

Work at arbitrary ambient and fiber levels. The local test is the exterior
product of the initial vertex in horizontal degree m with a vertical boundary.
In combination with the Reedy generators this cuts out precisely the HCFP
left fibrations. No assumption on the base or its Segal condition is needed.
-/
open CategoryTheory Limits MorphismProperty
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe
universe u v w
noncomputable section
set_option backward.isDefEq.respectTransparency false

def face (m n : ℕ) : Double where
  level k l := {z : Transfer.Arrow k m × Transfer.Arrow l n //
    (∀ i, z.1 i = 0) ∨ misses z.2}
  pull a b z := ⟨(z.val.1.comp a,z.val.2.comp b),
    z.property.imp (fun h i => h (a i)) (fun h => misses_comp h b)⟩
  id _ := rfl
  comp _ _ _ _ _ := rfl

def faceMap (m n : ℕ) : Hom (face m n) (rectangle m n) :=
  ⟨fun z => z.val,fun _ _ _ => rfl⟩

abbrev initial (m : ℕ) := SSet.Subcomplex.range (horizontalInitialVertex.{u} m)

theorem zero {m k : ℕ} (x : (Δ[m] : SSet.{u}) _⦋k⦌) :
    x ∈ (initial m).obj _ ↔ ∀ i, decode x i = 0 := by
  constructor
  · rintro ⟨a,rfl⟩ i
    rfl
  · intro h
    refine ⟨encode ⟨fun _ => 0,fun _ => le_rfl⟩,?_⟩
    apply SSet.stdSimplex.ext
    exact fun i => (h i).symm

def faceEquiv (m n : ℕ) : Double.Equiv (face m n)
    (forget (Exterior.union (initial.{u} m) (SSet.boundary n)).toFunctor) where
  hom := {
    app z := ⟨(encode z.val.1,encode z.val.2),z.property.imp (zero _).mpr (Reedy.boundary _).mpr⟩
    nat _ _ _ := rfl }
  inv := {
    app z := ⟨(decode z.val.1,decode z.val.2),
      z.property.imp (zero _).mp (Reedy.boundary _).mp⟩
    nat _ _ _ := rfl }
  left _ := rfl
  right z := Subtype.ext (Prod.ext (encode_decode z.val.1) (encode_decode z.val.2))

def faceComparison (m n : ℕ) : Comparison (faceMap m n)
    (raw (Exterior.union (initial.{u} m) (SSet.boundary n)).ι) :=
  ⟨faceEquiv m n, rect m n, fun _ => rfl⟩

private theorem uncurry_lifts {X Y : Double.{u}} {D E : BisimplicialSet.{u}}
    (b : D ⟶ E) (p : Hom X Y) :
    Lifts (raw (Functor.uncurry.map b)) p ↔ HasLiftingProperty b (map p) := by
  rw [Reedy.lifts, ← Functor.hasLiftingProperty_iff_of_isEquivalence Functor.currying.inverse]
  let e : BisimplicialSet.{u} ≌ Diagram.{u} := Functor.currying
  exact HasLiftingProperty.iff_of_arrow_iso_left (CategoryTheory.Arrow.isoMk
    (e.unitIso.app D) (e.unitIso.app E) (e.unitIso.hom.naturality b)).symm (map p)

def initialIso (m : ℕ) :
    CategoryTheory.Arrow.mk (initial.{u} m).ι ≅
      CategoryTheory.Arrow.mk (horizontalInitialVertex.{u} m) := by
  have : Mono (horizontalInitialVertex.{u} m) := by
    rw [NatTrans.mono_iff_mono_app]
    intro k
    apply (mono_iff_injective _).mpr
    intro x y _
    apply SSet.stdSimplex.ext
    exact fun _ => (show ∀ a b : Fin 1, a = b by decide) _ _
  symm
  refine CategoryTheory.Arrow.isoMk
    (asIso (SSet.Subcomplex.toRange (horizontalInitialVertex m)))
    (CategoryTheory.Iso.refl _) ?_
  rw [CategoryTheory.Iso.refl_hom, Category.comp_id]; rfl

theorem faceLift {X Y : Double.{u}} (p : Hom X Y) (m n : ℕ) :
    Lifts (faceMap m n) p ↔
      HasLiftingProperty (SSet.boundary n).ι
        (relativeHorizontalRestriction (map p) (horizontalInitialVertex m)) := by
  let A := initial.{u} m
  let B := SSet.boundary.{u} n
  let F := Exterior.pp A B
  have h : Lifts (faceMap m n) p ↔ Lifts (raw (Exterior.union A B).ι) p :=
    ⟨changeSource (faceComparison m n) p,changeSource (faceComparison m n).symm p⟩
  have e : Lifts (raw (Exterior.union A B).ι) p ↔ Lifts (raw (Functor.uncurry.map F.ι)) p := by
    rw [Reedy.lifts,Reedy.lifts]
    exact HasLiftingProperty.iff_of_arrow_iso_left (Exterior.comparison A B).symm (nat p)
  rw [h,e,uncurry_lifts,relativeHorizontalRestriction_hasLiftingProperty_iff_externalPushoutProduct]
  exact HasLiftingProperty.iff_of_arrow_iso_left
    (Functor.PushoutObjObj.ι_iso_of_iso_left (F := simplicialSpaceExternalProduct)
      (f₁ := CategoryTheory.Arrow.mk A.ι)
      (f₁' := CategoryTheory.Arrow.mk (horizontalInitialVertex m))
      (f₂ := CategoryTheory.Arrow.mk B.ι) F _ (initialIso m)) (map p)

def tests : Tests where
  Index := horns.Index ⊕ ℕ × ℕ
  m i := Sum.elim horns.m Prod.fst i
  n i := Sum.elim horns.n Prod.snd i
  domain := Sum.elim horns.domain (fun i => face i.1 i.2)
  inc := by
    rintro (j|j)
    · exact horns.inc j
    · exact faceMap j.1 j.2

theorem test_iff {X Y : Double.{u}} (p : Hom X Y) :
    tests.Pass p ↔ IsReedyLeftFibration (map p) := by
  constructor
  · intro h
    refine ⟨(hornTest _).mp ((horns_iff _).mp (fun j => h (Sum.inl j))),?_⟩
    intro m
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact (faceLift p m n).mp (h (Sum.inr (m,n)))
  · intro h i
    rcases i with j|j
    · exact (horns_iff _).mpr ((hornTest _).mpr h.1) j
    · exact (faceLift p j.1 j.2).mpr
        (h.2 j.1 (SSet.boundary j.2).ι inferInstance)

abbrev Spaces := Tests.codes.{u} tests
abbrev pointed := Tests.family.{u} tests

theorem generic_left : IsReedyLeftFibration (map pointed.{u}) :=
  (test_iff _).mp tests.generic_pass

theorem classified {E B : Double.{v}} (p : Hom E B) :
    Nonempty (Classification p pointed.{u}) ↔
      Nonempty (Presentation.{u} p) ∧ IsReedyLeftFibration (map p) :=
  (tests.classified p).trans (and_congr_right fun _ => test_iff p)

theorem classified_covariance {E B : Double.{v}} (p : Hom E B)
    (h : IsReedyFibrant (obj B)) (hp : Split.Fib p) :
    Nonempty (Classification p pointed.{u}) ↔
      Nonempty (Presentation.{u} p) ∧ Nonempty (Split.Parameter.Covariance.predicate h hp).Value :=
  (classified p).trans (and_congr_right fun _ => (Split.Parameter.Covariance.left h hp).symm)

end
end RSTT.Simplicial.DirectedUniverse
