import RezkGeometry.Transfer
import RezkGeometry.Identity

/-! Comparison of the remaining inverse data over the source object. -/
open HomotopicalAlgebra
namespace RSTT.Simplicial.Split.Classified
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
open RSTT.RezkComparison RSTT.RezkComparison.Fillers
open Pasting External
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {X W V : Double.{u}} (h : IsReedyFibrant (obj X))

open Pasting.Finite

/-- Any two full inverse diagrams over the same source are connected by
a relative path. A single choice of section over the diagonal works
for all parameters. -/
theorem basedPaths (c : IsCompleteSegalSpaceSpec (obj X))
    (P : Paths (source X)) (v : Split.Valid P) : Section P.q :=
  sectionOfTriv (path_trivial v ((source_iff c.1).mpr c.2))

theorem basedIdentity (c : IsCompleteSegalSpaceSpec (obj X))
    (P : Paths (source X)) (v : Split.Valid P)
    (d : Hom W (Pow X)) (x : Hom W X) (e : (source X).comp d = x) :
    ∃ p : Hom W P.H, P.source.comp p = d ∧ P.target.comp p = (Finite.identity X).comp x := by
  obtain ⟨s,r⟩ := basedPaths c P v
  let a : Hom W (diagonals (source X)) := Sec.extend d
    ⟨(Finite.identity X).comp x, (congrArg (fun f => Hom.comp f x) (source_identity X)).trans e.symm⟩
  refine ⟨s.comp a,Hom.ext fun z => ?_, Hom.ext fun z => ?_⟩
  · exact congrArg (Sec.drop (source X) (source X)).app (Hom.at r (a.app z))
  · exact congrArg (Sec.var (source X) (source X)).map.app (Hom.at r (a.app z))

/-- The space of choices has a path to the canonical degenerate diagram
over each source. This specializes to the generic diagram by taking
the parameter to be the entire exponential. -/
theorem compareIdentity (c : IsCompleteSegalSpaceSpec (obj X))
    (d : Hom W (Pow X)) (x : Hom W X) (e : (source X).comp d = x) :
    ∃ P : Paths (source X), Split.Valid P ∧
      ∃ p : Hom W P.H, P.source.comp p = d ∧ P.target.comp p = (Finite.identity X).comp x := by
  have t := (source_iff c.1).mpr c.2
  have f : Fib (source X) := by
    obtain ⟨M,k⟩ := compatible.{u}
    let _ := M
    exact (k.fib _).mp ((mem_trivialFibrations_iff _).mp ((k.triv _).mpr t)).1
  let D : Display admissible := ⟨_,_,source X,f⟩
  exact ⟨paths D,paths_valid D,basedIdentity c _ (paths_valid D) d x e⟩

end
end RSTT.Simplicial.Split.Classified
