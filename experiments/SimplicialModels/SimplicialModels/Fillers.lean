import SimplicialModels.Restriction

/-!
# Filler comparison and a test on ordinary nerves

The lifting condition on the interpreted restriction is equivalent to
an extension test for terms of the chosen dependent display over a
rectangle. The test retains compatibility with a prescribed term on
the wall. Strict unique filling is stronger and holds on ordinary nerves.
-/
namespace RSTT.Simplicial.Families
open Transfer Transfer.Double Diagrams

universe u v w r
variable {K : Double.{u}} {L : Double.{v}} {i : Hom K L}
  {X : Double.{w}} {W : Double.{r}}
noncomputable section

/-- For any change of parameter, the lifting property asks precisely for
extension of a term given over the smaller parameter. -/
theorem lifting (X : Double.{w}) {V : Double} (j : Hom V W) :
    Lifts j (restrict i X) ↔
      ∀ b : Hom W (Double.power K X), ∀ u : Fill i (b.comp j),
        ∃ v : Fill i b, Diagrams.pull v j = u := by
  constructor
  · intro h b u
    obtain ⟨a, e, y⟩ := h u.map b (asLift u).lies
    exact ⟨asFill ⟨a,y⟩, Sec.ext e⟩
  · intro h f b e
    obtain ⟨a,w⟩ := h b (asFill ⟨f,e⟩)
    exact ⟨a.map,congrArg Sec.map w,(asLift a).lies⟩

abbrev Horn (W X : Double) := Hom W (Double.power (geo horn₂₁) X)

abbrev Triangle {W X : Double} (b : Horn W X) := Fill (embed horn₂₁InSimplex) b

def WallExtension (X : Double.{w}) : Prop :=
  ∀ m n, ∀ b : Horn (rectangle m n) X, ∀ u : Triangle (b.comp (boundaryMap m n)),
    ∃ v : Triangle b, Diagrams.pull v (boundaryMap m n) = u

theorem interpreted_test (X : Double.{w}) : RectangleTest (interpreted X) ↔ WallExtension X := by
  rw [interpreted_eq]
  exact ⟨fun h m n => (lifting X _).mp (h m n), fun h m n => (lifting X _).mpr (h m n)⟩

theorem wall_a22 (X : Double.{w}) : WallExtension X ↔ RectangleTest (a22 X) :=
  (interpreted_test X).symm.trans (test X)

theorem wall_extends (X : Double.{w}) :
    WallExtension X ↔ ∀ m n, Extends (boundaryMap m n) (boxMap innerIncl) X :=
  (wall_a22 X).trans (a22_test X)

def canonical (h : Inverse (interpreted X)) (b : Horn W X) : Triangle b :=
  asFill ⟨h.inv.comp b,by
    rw [← show interpreted X = restrict (embed horn₂₁InSimplex) X from interpreted_eq _]
    exact congrArg (fun f => Hom.comp f b) h.right⟩

theorem uniqueFill (h : Inverse (interpreted X)) {b : Horn W X} (t : Triangle b) :
    canonical h b = t := by
  apply Sec.ext
  have l : (interpreted X).comp t.map = b := by
    rw [interpreted_eq]
    exact (asLift t).lies
  exact (congrArg h.inv.comp l.symm).trans (congrArg (fun f => Hom.comp f t.map) h.left)

/-- One coherent choice over the universal horn suffices. -/
def inverseOfFillers (s : ∀ b : Horn (Double.power (geo horn₂₁) X) X, Triangle b)
    (u : ∀ b : Horn (Double.power (geo (simplex 2)) X) X, ∀ r t : Triangle b, r = t) :
    Inverse (interpreted X) where
  inv := (s (.id _)).map
  left := by
    let t : Sec (restrict (embed horn₂₁InSimplex) X) (interpreted X) :=
      ⟨.id _, (interpreted_eq _).symm⟩
    have e := u (interpreted X) (Diagrams.pull (s (.id _)) (interpreted X)) (asFill t)
    exact congrArg Sec.map e
  right := by
    rw [interpreted_eq]
    exact (asLift (s (.id _))).lies

namespace Nerve

variable (C : Cat.{u,v})

/-- Compute an inverse via the external comparison and its inverse square. -/
def inverse : Inverse (interpreted C.object) :=
  (compare C.object).symm.transfer C.a22Inverse

def fill (b : Horn W C.object) : Triangle b := canonical (inverse C) b

theorem unique {b : Horn W C.object} (t : Triangle b) : fill C b = t :=
  uniqueFill (inverse C) t

theorem natural {V : Double} (b : Horn W C.object) (g : Hom V W) :
    Diagrams.pull (fill C b) g = fill C (b.comp g) := rfl

theorem wall : WallExtension C.object :=
  (interpreted_test C.object).mp (inverse C).test

open Cat
variable {m n : Nat}

/-- Every extension of the typed horn has the expected diagonal. -/
theorem diagonal {b : Horn W C.object} (t : Triangle b) (z : W.level m n)
    (i : Fin (m+1)) (q : Arrow 0 n) :
    edge (t.map.app z) (pin i) q diag =
      C.seq (edge (b.app z) (pin i) q bottom) (edge (b.app z) (pin i) q Transfer.right) := by
  have h : (rs55 C.object).app (t.map.app z) = b.app z := Hom.at (asLift t).lies z
  exact (composite (t.map.app z) i q).trans (congrArg
    (fun k : (C.diagrams (shape horn₂₁)).level m n =>
      C.seq (edge k (pin i) q bottom) (edge k (pin i) q Transfer.right)) h)

open Transfer.Examples in
/-- An ordinary application with parallel, noncommuting endomorphisms. -/
theorem bool_example :
    edge ((inverse boolEnd).inv.app hornInput) (pin 0) (.id 0) diag =
      (show Bool → Bool from fun _ => false) := by
  have h := diagonal boolEnd (fill boolEnd (.id _)) hornInput 0 (.id 0)
  change edge ((inverse boolEnd).inv.app hornInput) (pin 0) (.id 0) diag =
    boolEnd.seq (edge hornInput (pin 0) (.id 0) bottom)
      (edge hornInput (pin 0) (.id 0) Transfer.right) at h
  rw [read_bottom, read_right] at h
  exact h

end Nerve
end
end RSTT.Simplicial.Families
