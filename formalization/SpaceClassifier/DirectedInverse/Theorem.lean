import DirectedInverse.Recovery
import DirectedInverse.Right
import DirectedInverse.Codes
import DirectedUniverse.Criterion

/-!
# Directed univalence for small Reedy left fibrations

The concrete action chosen in the earlier experiment has a two-sided
homotopy inverse. The comparison criterion identifies the result with
a section of the internal equivalence predicate.
-/
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Inverse
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension Families.Covariant Transfer.Geometric
universe u v w r
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000


theorem left_inverse :
    Nonempty (Deformation (inverse.comp Action.comparison.{u}) (.id _)) :=
  arrow_path (s := .id _) (t := inverse.comp Action.comparison)
    Sweep.recover Sweep.recover_over Sweep.weak

theorem directed_univalence : Action.directedUnivalence.{u} :=
  Deformation.weak (Classical.choice left_inverse) (Classical.choice right_inverse)

theorem internal :
    Nonempty (Fibers.equivSection Action.Q Action.term.{u} Action.R) :=
  Action.criterion.mpr directed_univalence

theorem witnesses : Triv (Fibers.proofs Action.Q Action.term.{u} Action.R) :=
  Action.witness_space directed_univalence

section Parameters

variable {X : Double.{v}} {Y : Double.{w}} {P Q : Double.{u}}
  {f g : Hom P Q}

def deformAt (d : Deformation f g) (k : Hom X P) :
    Hom (prod X Vertical.interval) Q :=
  d.run.comp (Families.over k Vertical.interval)

theorem initialAt (d : Deformation f g) (k : Hom X P) :
    (deformAt d k).comp (V.endpoint X 0) = f.comp k :=
  congrArg (fun z => Hom.comp z k) d.start

theorem finalAt (d : Deformation f g) (k : Hom X P) :
    (deformAt d k).comp (V.endpoint X 1) = g.comp k :=
  congrArg (fun z => Hom.comp z k) d.finish

theorem natural (d : Deformation f g) (k : Hom X P) (l : Hom Y X) :
    deformAt d (k.comp l) = (deformAt d k).comp (Families.over l Vertical.interval) := rfl

theorem applies (x : Hom X Action.functions.{u}) :
    Action.endpoints.comp (inverse.comp x) = (Sec.drop Maps.endpoints Action.codes).comp x ∧
    ∃ h : Hom (prod X Vertical.interval) Action.functions,
      h.comp (V.endpoint X 0) = Action.comparison.comp (inverse.comp x) ∧
      h.comp (V.endpoint X 1) = x :=
  ⟨congrArg (fun z => Hom.comp z x) inverse_over,
    ⟨deformAt (Classical.choice right_inverse) x,initialAt _ _,finalAt _ _⟩⟩

theorem recovers (x : Hom X Action.arrows.{u}) :
    ∃ h : Hom (prod X Vertical.interval) Action.arrows,
      h.comp (V.endpoint X 0) = inverse.comp (Action.comparison.comp x) ∧
      h.comp (V.endpoint X 1) = x :=
  ⟨deformAt (Classical.choice left_inverse) x,initialAt _ _,finalAt _ _⟩

end Parameters

end
end RSTT.Simplicial.DirectedUniverse.Inverse
