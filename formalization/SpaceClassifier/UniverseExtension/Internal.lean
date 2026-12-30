import UniverseExtension.Witness
import ReedyModel.Equivalence

/-! The classifier of maps equipped with internal equivalence witnesses. -/
open CategoryTheory
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.UniverseExtension.Maps
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
universe u
set_option backward.isDefEq.respectTransparency false
variable {A B : Double.{u+1}}

variable (Q : Paths family.{u}) (R : Paths (sum family Q.q))

/-- The local-universe name of the internal equivalence predicate on a
classified function. Its Π ranges over targets and its body asserts
contractibility of the homotopy fiber. -/
abbrev predicateName (t : Hom A Object.{u}) :=
  (Split.encode (p := family) (a := target.comp t)
    (Paths.code (sum family Q.q) (Fibers.name (read t)))).map

theorem predicate_pull (t : Hom A Object.{u}) :
    predicateName Q t = (predicateName Q (.id _)).comp t := by
  let f := read (.id Object.{u})
  let k := Split.lift family target t
  have e : Fibers.name (read t) = (Fibers.name f).comp k :=
    name_pull (Fibers.field f) k
  have r : Paths.code (sum family Q.q) (Fibers.name (read t)) =
      (Paths.code (sum family Q.q) (Fibers.name f)).comp k :=
    (congrArg (Paths.code (sum family Q.q)) e).trans (Paths.code_pull _ _ k)
  exact (congrArg (fun b => (Split.encode (p := family) (a := target.comp t) b).map) r).trans
    (name_pull (Paths.code (sum family Q.q) (Fibers.name f)) t)

abbrev witness := Sec.drop (function family R.predicate) (predicateName Q (.id _))

theorem witness_fib (v : Valid Q) (w : Valid R) : Fib (witness Q R) := by
  have h := sum_fib genericReedy v.endpoints
  exact pull_fibration _ _ (function_fib genericReedy (sum_fib h (function_fib h w.endpoints)))

set_option maxHeartbeats 700000 in
theorem detects_witness (v : Valid Q) (w : Valid R) : Detects (witness Q R) where
  sound := by
    intro X t h
    obtain ⟨s⟩ := h
    apply (Fibers.equiv_iff (read t) genericReedy v w).mp
    let f := function family R.predicate
    let a := predicateName Q (.id _)
    let z := (Sec.var f a).pull s.map
    exact ⟨⟨z.map,z.lies.trans ((congrArg (fun x => a.comp x) s.lies).trans
      (predicate_pull Q t).symm)⟩⟩
  contractible := by
    intro X t h
    let f := function family R.predicate
    let a := predicateName Q (.id _)
    have H : Triv (Sec.drop f (a.comp t)) := by
      rw [show a.comp t = predicateName Q t from (predicate_pull Q t).symm]
      exact Fibers.witnesses (read t) genericReedy v w h
    exact (rectangleTest _).mp fun m n => ((join f a t).lifts _).mpr
      (((rectangleTest _).mpr H) m n)

/-- Shulman Lemma 2.1. A chosen internal witness of equivalence
on any subobject extends along the mono when the classifying function
on the whole base induces a weak equivalence. -/
theorem extend_witness (v : Valid Q) (w : Valid R)
    {i : Hom A B} (hi : Mono (Reedy.map i)) (t : Hom B Object.{u})
    (h : Weak (total (read t))) (s : Sec (witness Q R) (t.comp i)) :
    ∃ l : Sec (witness Q R) t, l.map.comp i = s.map :=
  sections_extend ((detects_witness Q R v w).contractible t h) hi (.id _) s

theorem second_trivial (v : Valid Q) (w : Valid R) : Triv (target.comp (witness Q R)) :=
  target_trivial _ (detects_witness Q R v w)

end RSTT.Simplicial.UniverseExtension.Maps
