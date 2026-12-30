import Diagrams.Split.Extend
import ReedyModel.Criterion

/-! A contractible type has a contractible space of contractions.
This stronger form permits an existing witness on a subobject to be preserved. -/
open CategoryTheory Limits HomotopicalAlgebra MorphismProperty
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.Split
open Transfer Double Families Transfer.Reedy
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {B E X Y V : Double.{u}} {p : Hom E B}

variable {F W : Double.{u}} {q : Hom F V} {a : Hom X B} {b : Hom (Sec.context p a) V}

theorem sections_extend (h : Triv (Sec.drop p a)) {i : Hom W Y} (hi : Mono (map i))
    (g : Hom Y X) : Extends p a i g := by
  rw [Triv,isReedyTrivialFibration_iff_rlp_monomorphisms] at h
  exact (extends_iff i).mp ((lifting _ _).mpr (h _ hi)) g

theorem pi_trivial (h : Triv (Sec.drop q b)) :
    Triv (Sec.drop (function p q) (encode b).map) := by
  rw [Triv,isReedyTrivialFibration_iff_rlp_monomorphisms]
  apply fromTests
  intro W Y i hi
  apply (extends_iff i).mpr
  intro g
  exact extends_pi i g (sections_extend h ((cartesian p (a.comp g) i).mono_fst_of_mono hi) _)

theorem sum_trivial (h : Triv (Sec.drop p a)) (k : Triv (Sec.drop q b)) :
    Triv (Sec.drop (sum p q) (encode b).map) := by
  rw [Triv,isReedyTrivialFibration_iff_rlp_monomorphisms]
  apply fromTests
  intro W Y i hi
  exact (extends_iff i).mpr fun g =>
    extends_sum i g (sections_extend h hi g) (sections_extend k hi)

theorem path_trivial {P : Paths p} (v : Valid P) (h : Triv p) : Triv P.q := by
  obtain ⟨M,c⟩ := compatible.{u}
  let _ := M
  have := (c.fib _).mpr v.endpoints
  have e : map P.r ≫ map P.source = 𝟙 _ := congrArg map P.src
  have : WeakEquivalence (map P.source) :=
    ((mem_trivialFibrations_iff _).mp ((c.triv _).mpr v.based)).2
  have : WeakEquivalence (map P.r) := weakEquivalence_of_postcomp_of_fac e
  exact (c.triv _).mp (endpoints_trivial (context p p).flip
    ((c.triv _).mpr h) (map P.r) (map P.q) e)

theorem contr_trivial {P : Paths p} (v : Valid P) (h : Triv (Sec.drop p a)) :
    Triv (Sec.drop P.predicate (Paths.code p a)) := by
  let d := Sec.drop p a
  let e : Hom (Sec.context p (a.comp d)) (diagonals d) :=
    Sec.extend (Sec.drop p (a.comp d)) ⟨lift p a d,rfl⟩
  have t := path_trivial (P.changeBase_valid a v) h
  refine sum_trivial h (pi_trivial (b := spokes (Sec.var p a)) ?_)
  rw [Triv,isReedyTrivialFibration_iff_rlp_monomorphisms] at t ⊢
  exact (monomorphisms _).rlp.of_isPullback (cartesian P.q (Paths.pairsOver p a) e) t

end
end RSTT.Simplicial.Split
