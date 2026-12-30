import ModalCodes

/-! A uniform lift from the end of a line over a homotopically constant base. -/
open CategoryTheory HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Modal
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension Transfer.Geometric Families.Covariant Inverse Transport
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 5000

namespace Resolved
variable {B E X Y : Double.{u}} {p : Hom E B}

def still (B : Double.{u}) : Hom B (Lines B) := curry (fst B intervalObject)

theorem still_end (B : Double.{u}) (i) : (atEnd B i).comp (still B) = .id B :=
  at_curry (fst B intervalObject) i

def units (p : Hom E B) : Hom E (Outputs p) := (finish p).comp (still E)

theorem var_triv (p : Hom E B) (h : Triv (atEnd B 1)) :
    Triv (Sec.var p (atEnd B 1)).map := by
  unfold Triv at *
  rw [isReedyTrivialFibration_iff_rlp_monomorphisms] at *
  exact (MorphismProperty.monomorphisms _).rlp.of_isPullback (context _ _).flip h

theorem lift_units (h : Triv (atEnd B 1)) {m : Hom X Y} (hm : Fib m) :
    Lifts (units p) m := by
  obtain ⟨M,c⟩ := compatible.{u}
  let _ := M
  let v := (Sec.var p (atEnd B 1)).map
  have e : map (units p) ≫ map v = 𝟙 _ := congrArg map (still_end E 1)
  have : WeakEquivalence (map v) :=
    ((mem_trivialFibrations_iff _).mp ((c.triv _).mpr (var_triv p h))).2
  have : WeakEquivalence (map (units p)) := weakEquivalence_of_postcomp_of_fac e
  have : Cofibration (map (units p)) := by
    rw [cofibration_iff,c.cof]
    refine (show Mono (map (units p)) from ⟨?_⟩)
    intro Z f g he
    simpa only [Category.assoc,e,Category.comp_id] using
      congrArg (fun t => t ≫ map v) he
  have : Fibration (map m) := (c.fib _).mpr hm
  exact (lifting _ _).mpr inferInstance

theorem backward (hp : Fib p) (h : Triv (atEnd B 1)) : Backward p := by
  obtain ⟨s,_,hs⟩ := lift_units (p := p) h (finish_fib hp) (still E) (.id _) rfl
  exact reverse_iff.mpr ⟨s,hs⟩

end Resolved
end
end RSTT.Simplicial.DirectedUniverse.Modal
