import ModalUniverses.Detection
import ModalUniverses.Universes

/-!
An ordinary code in a locked context can be tested after reading it
along the key. The resulting space code descends to the lock itself.
-/

namespace RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World
open RSTT.Simplicial RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Double
open RSTT.Simplicial.UniverseExtension

universe u

namespace CodesModel
variable {G D : World.{u+1}} (a : Hom G.lock.obj Codes.U.{u})

/-- A refinement after reading the code already refines the original
locked name. Its restriction recovers the given refinement strictly. -/
theorem descend_space (b : Hom G.obj Spaces.{u})
    (e : embed.comp b = a.comp G.unit) :
    ∃ c : Hom G.lock.obj Spaces.{u}, embed.comp c = a ∧ c.comp G.unit = b := by
  have lift {m n : Nat} (z : G.lock.obj.level m n) :
      ∃ y : Spaces.{u}.level m n, embed.app y = a.app z := by
    obtain ⟨x, rfl⟩ := G.unit_surjective m n z
    exact ⟨b.app x, Hom.at e x⟩
  let c : Hom G.lock.obj Spaces.{u} := {
    app := fun z => (lift z).choose
    nat := by
      intro k l m n i j z
      have h := (lift (G.lock.obj.pull i j z)).choose_spec.trans (a.nat i j z)
      rw [← (lift z).choose_spec, ← embed.nat] at h
      exact Subtype.ext (congrArg (fun v : Codes.U.{u}.level k l => v.val) h) }
  have hc : embed.comp c = a := Hom.ext fun z => (lift z).choose_spec
  exact ⟨c, hc, DirectedUniverse.cancel
    ((congrArg (fun f => Hom.comp f G.unit) hc).trans e.symm)⟩

/-- The counit detects space codes in the original locked context. -/
theorem extract_iff_space :
    Nonempty (AtPoint.criterion (G := G) (Codes.el a)).Value ↔
      ∃! c : Hom G.lock.obj Spaces.{u}, embed.comp c = a := by
  refine (Relative.left (G := G) (Codes.el a)).trans
    ((factor G (a.comp G.unit)).trans ?_)
  constructor
  · rintro ⟨b, e, _⟩
    obtain ⟨c, hc, _⟩ := descend_space (G := G) a b e
    exact ⟨c, hc, fun _ h => DirectedUniverse.cancel (h.trans hc.symm)⟩
  · rintro ⟨c, rfl, _⟩
    exact ⟨c.comp G.unit, rfl, fun _ h => DirectedUniverse.cancel h⟩

/-- After an arbitrary substitution, test vertical lines in the new
context and refine the name along the corresponding locked map. -/
theorem null_iff_space (q : Arr D G) :
    Nonempty ((Detection.iNull ((Codes.el a).pull G.unit)).pull q).Value ↔
      ∃! c : Hom D.lock.obj Spaces.{u}, embed.comp c = a.comp (freeze q) := by
  refine (Detection.detects (D := D) (G := G) (Codes.el a) q).symm.trans ?_
  rw [← AtPoint.reindex (D := D) (G := G) (Codes.el a) q]
  exact extract_iff_space (G := D) (a.comp (freeze q))

end CodesModel
end RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World
