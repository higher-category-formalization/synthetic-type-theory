import ModalUniverses.Detection
import ReedyModel.Parameter.MapPaths

/-!
The two implications in the relative interval test compare spaces of
witnesses. Neither predicate needs a global witness.
-/

open CategoryTheory HomotopicalAlgebra
namespace RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.Detection
open RSTT.Simplicial RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Double
open RSTT.Simplicial.Transfer.Reedy RSTT.Simplicial.Families RSTT.Simplicial.Split
open RSTT.Simplicial.Split.Parameter RSTT.Simplicial.Split.Parameter.Pasting AtPoint
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {X : Double.{u}} {A B : TypeOver X}

/-- If two locally propositional families admit maps both ways, every
such map is an equivalence. Both projections out of their product over
the base are trivial fibrations, by applying the predicates at one
another's generic elements. -/
theorem field_equivalence (ha : LocalProp A) (hb : LocalProp B)
    (f : Field A B) (g : Field B A) : Nonempty (equivalent A B f).Value := by
  let D : Display admissible.{u} :=
    ⟨_, _, sum A.d.p (paths B.d).q, sum_fib A.d.ok (paths_valid B.d).endpoints⟩
  apply (Fibers.equiv_iff (p := A.d.p) (q := B.d.p) (a := A.name) (b := B.name)
    f A.d.ok (paths_valid B.d) (paths_valid D)).mpr
  obtain ⟨M,c⟩ := compatible.{u}
  let _ := M
  have h₁ : WeakEquivalence (map (B.pull A.projection).projection) :=
    ((mem_trivialFibrations_iff _).mp ((c.triv _).mpr (hb A.projection ⟨f⟩))).2
  have h₂ : WeakEquivalence (map (A.pull B.projection).projection) :=
    ((mem_trivialFibrations_iff _).mp ((c.triv _).mpr (ha B.projection ⟨g⟩))).2
  have hs : WeakEquivalence (map (Split.graph f)) :=
    weakEquivalence_of_postcomp_of_fac
      (show map (Split.graph f) ≫ map (B.pull A.projection).projection = 𝟙 _ from rfl)
  have h : WeakEquivalence (map (Split.lift B.d.p B.name A.projection)) := by
    have pb := (cartesian B.d.p B.name A.projection).flip
    have pb' := cartesian A.d.p A.name B.projection
    rw [← pb.isoIsPullback_hom_snd _ _ pb']
    exact inferInstanceAs (WeakEquivalence
      ((pb.isoIsPullback _ _ pb').hom ≫ map (A.pull B.projection).projection))
  unfold Levelwise
  rw [← c.weak, ← weakEquivalence_iff]
  exact inferInstanceAs (WeakEquivalence (map (Split.graph f) ≫ map (Split.lift B.d.p B.name A.projection)))

variable {G : World.{u}} (T : Fam G.lock)

private theorem equivProp (A B : TypeOver X) (f : Field A B) : LocalProp (equivalent A B f) :=
  LocalProp.pi B _ (LocalProp.contraction (Parameter.fiber A B f))

theorem toLines_equiv :
    Nonempty (equivalent (criterion (G := G) T) (iNull (T.pull G.unit)) (toLines (G := G) T)).Value :=
  field_equivalence (equivProp (G.boxTy T) (T.pull G.unit) (G.counit T))
    (equivProp (T.pull G.unit) (lines (T.pull G.unit)) (insert (T.pull G.unit)))
    (toLines (G := G) T) (fromLines (G := G) T)

theorem fromLines_equiv :
    Nonempty (equivalent (iNull (T.pull G.unit)) (criterion (G := G) T) (fromLines (G := G) T)).Value :=
  field_equivalence (equivProp (T.pull G.unit) (lines (T.pull G.unit)) (insert (T.pull G.unit)))
    (equivProp (G.boxTy T) (T.pull G.unit) (G.counit T))
    (fromLines (G := G) T) (toLines (G := G) T)

end
end RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.Detection
