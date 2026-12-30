import Diagrams.Split.Fibers
import ReedyModel.Trivial
import ReedyModel.LocalUniverses

/-! Internal equivalences in an arbitrary ordinary context detect
levelwise weak equivalences of total objects. -/
open HigherToposTheory Opposite
open scoped SSet.modelCategoryQuillen
open CategoryTheory Limits HomotopicalAlgebra MorphismProperty
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.Split
open Transfer Double Families Transfer.Reedy
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {B E X Y V : Double.{u}} {p : Hom E B}

local instance kanModel : ModelCategory SSet.{u} := kanQuillenModelCategory

def Levelwise (f : Hom X Y) : Prop :=
  diagramWeakEquivalences SimplexCategoryᵒᵖ SSet.{u} (map f)

namespace Fibers
variable {F : Double.{u}} {q : Hom F V} {a : Hom X B} {b : Hom X V}
  {Q : Paths q} (f : Sec q (b.comp (left p a))) {R : Paths (sum p Q.q)}

def packIso : obj (space Q f) ≅ obj (based Q f) where
  hom := map (packPath Q f)
  inv := map (unpackPath Q f)
  hom_inv_id := congrArg map (unpack_pack Q f)
  inv_hom_id := congrArg map (pack_unpack Q f)

theorem project_iff (hp : Fib p) (v : Valid Q) :
    Triv (project Q f) ↔ Levelwise (total f) := by
  obtain ⟨M,c⟩ := compatible.{u}
  let _ := M
  have := (c.fib _).mpr (pull_fibration _ (name f) (sum_fib hp v.endpoints))
  have e : map (Q.reflAt f.map) ≫ map (Sec.drop Q.source f.map) = 𝟙 _ := rfl
  have : WeakEquivalence (map (Sec.drop Q.source f.map)) :=
    ((mem_trivialFibrations_iff _).mp ((c.triv _).mpr (pull_triv f.map v.based))).2
  have := weakEquivalence_of_postcomp_of_fac e
  have : WeakEquivalence (map (includePath Q f)) :=
    inferInstanceAs (WeakEquivalence (map (Q.reflAt f.map) ≫ (packIso (Q := Q) f).inv))
  have k : map (includePath Q f) ≫ map (project Q f) = map (total f) :=
    congrArg map (factor Q f)
  unfold Levelwise Triv
  rw [← c.weak,← weakEquivalence_iff,← c.triv,mem_trivialFibrations_iff]
  exact ⟨fun h => by
    have := h.2
    rw [← k]; infer_instance, fun h => ⟨inferInstance,weakEquivalence_of_precomp_of_fac k⟩⟩

theorem equiv_iff (hp : Fib p) (v : Valid Q) (w : Valid R) :
    Nonempty (equivSection Q f R) ↔ Levelwise (total f) :=
  (reads Q f R).trans ((R.contraction_iff _ (sum_fib hp v.endpoints) w).trans
    (project_iff f hp v))

abbrev proofs (Q : Paths q) (f : Sec q (b.comp (left p a))) (R : Paths (sum p Q.q)) :=
  Sec.drop (function q R.predicate) (encode (p := q) (a := b) (Paths.code _ (name f))).map

theorem witnesses (hp : Fib p) (v : Valid Q) (w : Valid R) (h : Levelwise (total f)) :
    Triv (proofs Q f R) :=
  pi_trivial (contr_trivial w ((project_iff f hp v).mpr h))

end Fibers

end
end RSTT.Simplicial.Split
