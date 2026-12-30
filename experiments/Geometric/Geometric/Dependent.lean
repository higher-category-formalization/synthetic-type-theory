import Geometric.Comparison
import SimplicialModels.Diagrams

/-!
# A retract of dependent extensions for each base parameter

A retract of inclusions induces a retract of extension types in the
split display interpretation. The target display p is arbitrary. The
name on the larger domain is pulled back along the retraction, and the
boundary on its source is pulled back along the source retraction.
-/
namespace RSTT.Simplicial.Transfer.Geometric.Retract
open Double Families Families.Extension

universe u v w x y z l h
variable {A : Space.{u}} {B : Space.{v}} {C : Space.{w}} {D : Space.{x}}
  {i : Map A B} {j : Map C D} (r : Retract i j)
  {E : Double.{y}} {P : Double.{z}} {p : Hom E P}
  {W : Double.{l}} {V : Double.{h}} {a : Hom (prod W (horiz B)) P}
  {b : Sec p (a.comp (base W (horizontal i)))}

/-- The family on the full product is the pullback of the original name. -/
def family (a : Hom (prod W (horiz B)) P) :
    Hom (prod W (horiz D)) P := a.comp (base W (horizontal r.cut))

/-- The source of the pushout product has its boundary value fixed. -/
def prescribed (b : Sec p (a.comp (base W (horizontal i)))) :
    Sec p ((r.family a).comp (base W (horizontal j))) :=
  ⟨b.map.comp (base W (horizontal r.rimCut)), Hom.ext fun z =>
    (Hom.at b.lies (z.1, r.rimCut.app z.2)).trans
      (congrArg a.app (Prod.ext rfl (r.cut_comm z.2).symm))⟩

/-- Pull a section and its boundary to the larger weight. -/
def up (t : Term b) : Term (i := horizontal j) (a := r.family a) (r.prescribed b) := by
  refine ⟨(restrict (horizontal r.cut) E).comp t.map, (classify _).mpr ?_⟩
  let h := (classify _).mp t.lies
  exact ⟨Hom.ext fun z => Hom.at h.1 (z.1, r.cut.app z.2),
    Hom.ext fun z => (congrArg (fun y => (uncurry t.map).app (z.1,y)) (r.cut_comm z.2)).trans
      (Hom.at h.2 (z.1, r.rimCut.app z.2))⟩

/-- Restrict along the chosen copy of the smaller weight. -/
def down (t : Term (i := horizontal j) (a := r.family a) (r.prescribed b)) :
    Term b := by
  refine ⟨(restrict (horizontal r.diagonal) E).comp t.map, (classify _).mpr ?_⟩
  let h := (classify _).mp t.lies
  constructor
  · exact Hom.ext fun z => (Hom.at h.1 (z.1, r.diagonal.app z.2)).trans
      (congrArg a.app (Prod.ext rfl (r.fixed z.2)))
  · exact Hom.ext fun z =>
      (congrArg (fun y => (uncurry t.map).app (z.1,y)) (r.diagonal_comm z.2)).trans
        ((Hom.at h.2 (z.1, r.rimDiagonal.app z.2)).trans
          (congrArg (fun y => b.map.app (z.1,y)) (r.rimFixed z.2)))

theorem down_up (t : Term b) : r.down (r.up t) = t := by
  apply Sec.ext
  apply Hom.ext
  intro m n z
  exact Hom.ext fun q => congrArg (t.map.app z).app (Prod.ext rfl (r.fixed q.2))

theorem up_open (t : Term b) :
    (openBody (r.up t)).sectionOn.map =
      (openBody t).sectionOn.map.comp (base W (horizontal r.cut)) := rfl

theorem down_open (t : Term (i := horizontal j) (a := r.family a) (r.prescribed b)) :
    (openBody (r.down t)).sectionOn.map =
      (openBody t).sectionOn.map.comp (base W (horizontal r.diagonal)) := rfl

theorem up_reindex (t : Term b) (f : Hom V W) :
    r.up (reindex t f) = reindex (r.up t) f := rfl

theorem down_reindex (t : Term (i := horizontal j) (a := r.family a) (r.prescribed b))
    (f : Hom V W) :
    r.down (a := a.comp (over f _)) (b := b.pull (over f _)) (reindex t f) =
      reindex (r.down t) f := rfl

end RSTT.Simplicial.Transfer.Geometric.Retract
