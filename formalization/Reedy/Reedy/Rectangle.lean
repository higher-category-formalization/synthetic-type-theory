import Reedy.Diagram
import Weighted.Matching
import LeanFormalizations.CompleteSegalSpaces.BisimplicialReedyTrivialLifting

/-! Rectangle tests are precisely trivial fibrations. The wall has both
faces, including in degree zero. The comparison works at any universe. -/
open CategoryTheory Opposite
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces

namespace RSTT.Simplicial.Transfer.Reedy
open Double
universe u

universe v w r s t

theorem changeSource {A : Double.{u}} {B : Double.{v}} {C : Double.{w}} {D : Double.{r}}
    {X : Double.{s}} {Y : Double.{t}} {i : Hom A B} {j : Hom C D}
    (e : Comparison i j) (p : Hom X Y) (h : Lifts i p) : Lifts j p := by
  intro f g l
  obtain ⟨a, a₁, a₂⟩ := h (f.comp e.source.hom) (g.comp e.target.hom)
    (Hom.ext fun z => (Hom.at l (e.source.hom.app z)).trans (congrArg g.app (e.comm z).symm))
  refine ⟨a.comp e.target.inv, Hom.ext ?_, Hom.ext ?_⟩
  · intro m n z
    exact (congrArg a.app (e.symm.comm z)).trans
      ((Hom.at a₁ (e.source.inv.app z)).trans (congrArg f.app (e.source.right z)))
  · intro m n z
    exact (Hom.at a₂ (e.target.inv.app z)).trans (congrArg g.app (e.target.right z))

def encode {m n : ℕ} (a : Transfer.Arrow m n) : (Δ[n] : SSet.{u}) _⦋m⦌ :=
  SSet.stdSimplex.objEquiv.symm (write a)

def decode {m n : ℕ} (x : (Δ[n] : SSet.{u}) _⦋m⦌) : Transfer.Arrow m n :=
  read (SSet.stdSimplex.objEquiv x)

theorem encode_decode {m n : ℕ} (x : (Δ[n] : SSet.{u}) _⦋m⦌) :
    encode (decode x) = x := by
  apply SSet.stdSimplex.ext; intro i; rfl

theorem boundary {m n : ℕ} (x : (Δ[n] : SSet.{u}) _⦋m⦌) :
    x ∈ (SSet.boundary n).obj _ ↔ misses (decode x) := by
  rw [SSet.mem_boundary_iff_notMem_range]
  simp only [Set.mem_range, not_exists]
  rfl

def rect (m n : ℕ) : Double.Equiv (rectangle m n) (forget (exteriorStdPresheaf.{u} m n)) where
  hom := {
    app z := (encode z.1, encode z.2)
    nat _ _ _ := rfl }
  inv := {
    app z := (decode z.1, decode z.2)
    nat _ _ _ := rfl }
  left _ := rfl
  right z := Prod.ext (encode_decode z.1) (encode_decode z.2)

def wallIso (m n : ℕ) : Double.Equiv (wall m n)
    (forget (exteriorStdBoundary.{u} m n).toFunctor) where
  hom := {
    app z := ⟨(encode z.val.1, encode z.val.2),
      z.property.imp (boundary _).mpr (boundary _).mpr⟩
    nat _ _ _ := rfl }
  inv := {
    app z := ⟨(decode z.val.1, decode z.val.2),
      Or.imp (boundary _).mp (boundary _).mp z.property⟩
    nat _ _ _ := rfl }
  left _ := rfl
  right z := Subtype.ext (Prod.ext (encode_decode z.val.1) (encode_decode z.val.2))

def wallComparison (m n : ℕ) :
    Comparison (boundaryMap m n) (raw (exteriorStdBoundary.{u} m n).ι) :=
  ⟨wallIso m n, rect m n, fun _ => rfl⟩

variable {X Y : Double.{u}}

theorem rectangleTest (p : Hom X Y) :
    RectangleTest p ↔ IsReedyTrivialFibration (map p) := by
  rw [isReedyTrivialFibration_iff_rlp_monomorphisms]
  let e : BisimplicialSet.{u} ≌ Diagram.{u} := Functor.currying
  have step (m n : ℕ) :
      Lifts (boundaryMap m n) p ↔
        HasLiftingProperty (exteriorStdBoundary.{u} m n).ι (e.functor.map (map p)) := by
    let i := (exteriorStdBoundary.{u} m n).ι
    have k : Lifts (boundaryMap m n) p ↔ Lifts (raw i) p :=
      ⟨changeSource (wallComparison m n) p, changeSource (wallComparison m n).symm p⟩
    rw [k, lifts]
    let t : CategoryTheory.Arrow.mk (e.functor.map (map p)) ≅ CategoryTheory.Arrow.mk (nat p) :=
      CategoryTheory.Arrow.isoMk (e.counitIso.app (diagram X))
      (e.counitIso.app (diagram Y)) (e.counitIso.hom.naturality (nat p)).symm
    exact HasLiftingProperty.iff_of_arrow_iso_right i t.symm
  constructor
  · intro h A B i hi
    let _ : Mono i := hi
    exact hasLiftingProperty_of_exteriorStdBoundary i (map p) fun d =>
      (step d.1 d.2).mp (h _ _)
  · intro h m n
    apply (step m n).mpr
    rw [← Functor.hasLiftingProperty_iff_of_isEquivalence e.inverse]
    let t : CategoryTheory.Arrow.mk (map p) ≅ CategoryTheory.Arrow.mk (e.inverse.map (e.functor.map (map p))) :=
      CategoryTheory.Arrow.isoMk (e.unitIso.app (obj X)) (e.unitIso.app (obj Y))
        (e.unitIso.hom.naturality (map p)).symm
    exact (HasLiftingProperty.iff_of_arrow_iso_right _ t).mp (h _ inferInstance)

theorem matching (p : Hom X Y) :
    Weighted.MatchingTest p ↔ IsReedyTrivialFibration (map p) :=
  (Weighted.matching_test p).trans (rectangleTest p)

end RSTT.Simplicial.Transfer.Reedy
