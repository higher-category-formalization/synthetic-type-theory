import YonedaGeometry.Boundary

/-! The total space of the interpreted outgoing family represents
lines with source a. Its target is the variable in the outer product. -/
namespace RSTT.Simplicial.Split.External
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
set_option maxRecDepth 4096

namespace Lines
open Pasting
variable (I : Input.{u}) (a : Hom terminal I.X) {W : Double.{u}}

abbrev A := (arrows I a).total
abbrev target : Hom (A I a) I.X := (objAt I).comp (arrows I a).projection
abbrev genericLine : Pasting.Path (A I a) I.X :=
  uncurry (fresh (arrows I a).forget).map

theorem boundary (b : Hom W (T I).total) (z : Hom W (Double.power Line I.X)) :
    (arrows I a).d.p.comp z = (arrows I a).name.comp b ↔
      src (uncurry z) = a.comp (Split.forget W) ∧ tgt (uncurry z) = (objAt I).comp b := by
  change (Extension.display endsIn (Split.forget I.X)).comp z =
    (Extension.name (bdy I a)).comp b ↔ _
  rw [← Extension.name_pull, Extension.classify]
  have k : (fixed I a).comp b = a.comp (Split.forget W) :=
    congrArg a.comp (Free.intoTerminal ((T I).projection.comp b) (Split.forget W))
  exact (and_iff_right (Free.intoTerminal _ _)).trans
    ((Pasting.endpoints (fixed I a) (objAt I) b (uncurry z)).trans
      (and_congr_left' (iff_of_eq (congrArg (src (uncurry z) = ·) k))))

abbrev Based (W : Double.{u}) := {z : Pasting.Path W I.X // src z = a.comp (Split.forget W)}

def atTarget (z : Pasting.Path W I.X) : Hom W (T I).total :=
  Sec.extend (Split.forget W) ⟨tgt z,rfl⟩

theorem onPath (b : Hom W (A I a)) :
    src ((genericLine I a).comp (over b Line)) = a.comp (Split.forget W) ∧
    tgt ((genericLine I a).comp (over b Line)) = (target I a).comp b := by
  rw [genericLine,← uncurry_pre]
  exact (boundary I a ((arrows I a).projection.comp b) _).mp
    ((fresh (arrows I a).forget).pull b).lies

def fromPath (z : Based I a W) : Hom W (A I a) :=
  Sec.extend (atTarget I z.val)
    ⟨curry z.val,(boundary I a _ _).mpr (by rw [uncurry_curry]; exact ⟨z.property,rfl⟩)⟩

theorem recoverPath (z : Based I a W) :
    (genericLine I a).comp (over (fromPath I a z) Line) = z.val := by
  rw [genericLine,← uncurry_pre]
  exact uncurry_curry z.val

def represents (W : Double.{u}) : Hom W (A I a) ≃ Based I a W where
  toFun b := ⟨(genericLine I a).comp (over b Line),(onPath I a b).1⟩
  invFun := fromPath I a
  right_inv z := Subtype.ext (recoverPath I a z)
  left_inv b := by
    let y := (genericLine I a).comp (over b Line)
    have r : curry y = (fresh (arrows I a).forget).map.comp b := by
      unfold y genericLine
      rw [← uncurry_pre,curry_uncurry]
    apply Hom.ext
    intro m n x
    refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) (Hom.at r x))
    · exact Hom.at (Free.intoTerminal (Split.forget W) ((T I).projection.comp
        ((arrows I a).projection.comp b))) x
    · exact Hom.at (onPath I a b).2 x

def constant : Based I a terminal := ⟨a.comp (fst _ _),by
  exact congrArg a.comp (Free.intoTerminal (.id terminal) (Split.forget terminal))⟩

def unit : Hom terminal (A I a) := fromPath I a (constant I a)

theorem atUnit : (target I a).comp (unit I a) = a := rfl

end Lines

end
end RSTT.Simplicial.Split.External
