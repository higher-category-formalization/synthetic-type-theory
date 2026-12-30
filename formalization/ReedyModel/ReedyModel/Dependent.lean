import ReedyModel.Proper
import Diagrams.Split.Dependent
import Reedy.Native

/-! Frobenius reciprocity for lifting and the dependent product. -/
open CategoryTheory Opposite Limits HomotopicalAlgebra MorphismProperty
open HigherToposTheory LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.Split
open Transfer Double Families Transfer.Reedy
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {B E Y X W : Double.{u}} {p : Hom E B} {q : Hom Y E}

abbrev Fib (p : Hom E B) := IsReedyFibration (map p)
abbrev Triv (p : Hom E B) := IsReedyTrivialFibration (map p)

theorem cartesian (p : Hom E B) (a : Hom X B) (i : Hom W X) :
    IsPullback (map (lift p a i)) (map (Sec.drop p (a.comp i)))
      (map (Sec.drop p a)) (map i) :=
  IsPullback.of_right (h₁₂ := map (Sec.var p a).map) (h₂₂ := map a)
    (context p (a.comp i)) rfl (context p a)

def down {U V : BisimplicialSet.{u}} (b : U ⟶ V) : Hom (dataOf U) (dataOf V) :=
  raw (Functor.uncurry.map b)

def arrowIso {U V : BisimplicialSet.{u}} (b : U ⟶ V) :
    CategoryTheory.Arrow.mk (map (down b)) ≅ CategoryTheory.Arrow.mk b :=
  CategoryTheory.Arrow.isoMk (present U) (present V) (by ext i j z; rfl)

theorem lifting (i : Hom W X) (p : Hom E B) :
    Lifts i p ↔ HasLiftingProperty (map i) (map p) := by
  change Lifts (raw (nat i)) p ↔ _
  rw [Reedy.lifts, ← Functor.hasLiftingProperty_iff_of_isEquivalence Functor.currying.inverse]
  rfl

theorem fromTests (P : MorphismProperty BisimplicialSet.{u}) [P.RespectsIso]
    (p : Hom E B) (h : ∀ ⦃W X : Double.{u}⦄ (i : Hom W X), P (map i) → Lifts i p) :
    P.rlp (map p) := by
  intro U V b hb
  exact (HasLiftingProperty.iff_of_arrow_iso_left (arrowIso b) (map p)).mp
    ((lifting _ _).mp (h _ ((P.arrow_mk_iso_iff (arrowIso b)).mpr hb)))

theorem dependent_fib (hp : Fib p) (hq : Fib q) : Fib (dependent p q) := by
  obtain ⟨M, c⟩ := compatible.{u}
  let _ := M
  apply (c.fib _).mp
  rw [fibration_iff, ← trivialCofibrations_rlp]
  apply fromTests
  intro W X i hi
  apply transpose_lifts
  intro a
  have sq := cartesian p a i
  obtain ⟨hc, hw⟩ := (mem_trivialCofibrations_iff _).mp hi
  have hm : Mono (map i) := by
    have e := (cofibration_iff _).mp hc
    rw [c.cof] at e
    exact e
  have : Cofibration (map (lift p a i)) := by
    rw [cofibration_iff,c.cof]
    exact sq.mono_fst_of_mono
  have : WeakEquivalence (map (lift p a i)) :=
    (isRightProper_iff _).mp c.proper sq.flip ((c.fib _).mpr (pull_fibration p a hp)) hw
  have : Fibration (map q) := (c.fib _).mpr hq
  exact (lifting _ _).mpr inferInstance

theorem dependent_triv (hq : Triv q) : Triv (dependent p q) := by
  unfold Triv at *
  rw [isReedyTrivialFibration_iff_rlp_monomorphisms] at *
  apply fromTests
  intro W X i hi
  apply transpose_lifts
  intro a
  exact (lifting _ _).mpr (hq _ ((cartesian p a i).mono_fst_of_mono hi))

end
end RSTT.Simplicial.Split
