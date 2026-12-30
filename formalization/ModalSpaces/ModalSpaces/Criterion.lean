import ModalSpaces.Transport

/-!
# A transport test for the variance restriction

Only the domain of a space-valued product has this extra obligation.
It is imposed on one arrow object, with all probes still available.
-/
open CategoryTheory HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Modal
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension Transfer.Geometric Families.Covariant Inverse
universe u v w
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096

namespace Transport
variable {E B Y : Double.{u}} {p : Hom E B} {q : Hom Y E}

private def pointPower (E : Double.{u}) : Double.Equiv (Double.power Families.one E) E where
  hom := ⟨fun {m n} z => z.app (top m n,()),fun _ _ z => z.nat _ _ (top _ _,())⟩
  inv := curry (fst E Families.one)
  left z := Hom.ext fun x => (z.nat x.1.1 x.1.2 (top _ _,())).symm
  right z := E.id z

private def square (p : Hom E B) :
    Comparison (Extension.display (Obstruction.vertex 1) p) (finish p) where
  source := ⟨.id _,.id _,fun _ => rfl,fun _ => rfl⟩
  target := Start.change (pointPower E) ⟨.id _,.id _,fun _ => rfl,fun _ => rfl⟩
    (pointPower B) rfl rfl
  comm _ := rfl

theorem finish_fib (hp : Fib p) : Fib (finish p) := by
  have hm : Mono (map (grow.{u} (Obstruction.vertex 1))) := by
    apply (NatTrans.mono_iff_mono_app _).mpr
    intro m
    apply (NatTrans.mono_iff_mono_app _).mpr
    intro n
    apply (mono_iff_injective _).mpr
    exact fun _ _ _ => ULift.ext rfl
  have t := (hornTest _).mpr (@Weights.fib _ _ _ _ (Obstruction.vertex 1) hm _ hp)
  exact (hornTest _).mp fun m n j => ((square p).lifts _).mp (t m n j)

theorem finish_triv_iff (hp : IsReedyLeftFibration (map p)) (s : Forward p) :
    Triv (finish p) ↔ Levelwise (go s) := by
  obtain ⟨M,c⟩ := compatible.{u}
  let _ := M
  have := (c.fib _).mpr (finish_fib hp.1)
  have : WeakEquivalence (map (a29 p)) :=
    ((mem_trivialFibrations_iff _).mp ((c.triv _).mpr (starts hp))).2
  have e : map s.lift ≫ map (a29 p) = 𝟙 _ := congrArg map s.along
  have : WeakEquivalence (map s.lift) := weakEquivalence_of_postcomp_of_fac e
  unfold Levelwise Triv
  rw [← c.weak,← weakEquivalence_iff,← c.triv,mem_trivialFibrations_iff]
  have k : map s.lift ≫ map (finish p) = map (go s) := rfl
  constructor
  · rintro ⟨_,h⟩
    rw [← k]
    infer_instance
  · intro h
    exact ⟨inferInstance,weakEquivalence_of_precomp_of_fac k⟩

theorem backward_iff (hp : IsReedyLeftFibration (map p)) (s : Forward p) :
    Backward p ↔ Levelwise (go s) := by
  rw [reverse_iff]
  constructor
  · exact fun ⟨r⟩ => weak hp s r
  · intro h
    obtain ⟨r,e⟩ := section_of_triv ((finish_triv_iff hp s).mpr h)
    exact ⟨r,e⟩

theorem finish_test (hp : IsReedyLeftFibration (map p)) :
    Backward p ↔ Triv (finish p) := by
  obtain ⟨s⟩ := forward hp
  exact (backward_iff hp s).trans (finish_triv_iff hp s).symm

theorem independent (hp : IsReedyLeftFibration (map p)) (s t : Forward p) :
    Levelwise (go s) ↔ Levelwise (go t) :=
  (backward_iff hp s).symm.trans (backward_iff hp t)

theorem product_of_equivalence (hp : IsReedyLeftFibration (map p)) (s : Forward p)
    (e : Levelwise (go s)) (hq : IsReedyLeftFibration (map q)) :
    IsReedyLeftFibration (map (dependent p q)) :=
  product_fibration hp.1 ((backward_iff hp s).mpr e) hq

def classified_product (hp : IsReedyLeftFibration (map p)) (s : Forward p)
    (e : Levelwise (go s)) (hq : IsReedyLeftFibration (map q))
    (a : Presentation.{v} p) (b : Presentation.{w} q) :
    Classification (dependent p q) pointed.{max v w} :=
  product_classification hp.1 ((backward_iff hp s).mpr e) ((test_iff q).mpr hq) a b

end Transport
end
end RSTT.Simplicial.DirectedUniverse.Modal
