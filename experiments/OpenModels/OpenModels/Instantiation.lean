import OpenModels.Transfer

/-!
# Instantiating a schematic theorem at arbitrary Lean types

The input, the output family and the point carrier may all live at
different universe levels. No code or resizing assumption is involved.
-/
namespace RSTT.OpenSemantics.Graph
open OpenOrdinary Interpretation Simplicial
open Relative (push)
universe u v w z
noncomputable section

variable {M : Interpretation.{u} sig} {G : Ground.{v}}

def Comparison.along {R : Relation M G} {p : PER R} {K : Type w} {L : Type z}
    (q : Comparison p K) (f : L → K) (r : Inverse f) : Comparison p L where
  realize x := q.realize (f x)
  valid x := q.valid (f x)
  faithful x y e := (r.left x).symm.trans ((congrArg r.inv (q.faithful _ _ e)).trans (r.left y))
  covers a h := by
    obtain ⟨k, e⟩ := q.covers a h
    exact ⟨r.inv k, (r.right k).symm ▸ e⟩

namespace Instance
open Transfer

def start : Base theory 0 := ⟨CubeCtx.empty, []⟩

def wf : WFContext start .nil := .nil .nil

def empty (M : Interpretation sig) (G : Ground) : Store M G 0 := Fin.elim0

theorem valid (M : Interpretation sig) (G : Ground) :
    Valid start .nil Fin.elim0 (empty M G) (empty M G) :=
  ⟨fun i => Fin.elim0 i, (fun _ h => by cases h), trivial⟩

variable (ok : M.Models theory) (X : Type v) (Y : X → Type w)

/-- The same syntax is replayed at new parameters. -/
abbrev BaseEvidence := Segal.Evidence ok (valid M (assignLift X Y)) (.domainF 0 wf)

def generic : HasType start (.snoc .nil (.domain 0)) (.var 0) (.domain 0) :=
  .var (.snoc wf (.domainF 0 wf)) 0

abbrev atX (M : Interpretation sig) (x : X) :=
  push (empty M (assignLift X Y)) (Display.input 0 ⟨x⟩)

theorem validAt (M : Interpretation sig) (x : X) :
    Valid start (.snoc .nil (.domain 0)) Fin.elim0 (atX X Y M x) (atX X Y M x) :=
  (valid M (assignLift X Y)).extend (A := .domain 0) trivial ⟨⟨x⟩,rfl,rfl⟩

abbrev FiberEvidence (x : X) := Segal.Evidence ok (validAt X Y M x) (.fiberF generic)
abbrev ProductEvidence := Segal.Evidence ok (valid M (assignLift X Y)) (Display.formed wf 0)

/-- The ambient predicate on the right mentions only Lean functions with
values in X and the selected interpretation of the interval. -/
theorem base :
    Nonempty (BaseEvidence ok X Y) ↔ Nonempty (Inverse (hornRestriction ok X)) := by
  apply criterion ok (valid M (assignLift X Y)) (.domainF 0 wf) _
  exact (Display.base 0 _).along ULift.up ⟨ULift.down, fun _ => rfl, fun _ => rfl⟩

theorem fiber (x : X) :
    Nonempty (FiberEvidence ok X Y x) ↔ Nonempty (Inverse (hornRestriction ok (Y x))) := by
  apply criterion ok (validAt X Y M x) (.fiberF generic) _
  exact (Display.fiber (G := assignLift X Y) 0 ⟨x⟩ _).along ULift.up
    ⟨ULift.down, fun _ => rfl, fun _ => rfl⟩

theorem product :
    Nonempty (ProductEvidence ok X Y) ↔
      Nonempty (Inverse (hornRestriction ok ((x : X) → Y x))) := by
  apply criterion ok (valid M (assignLift X Y)) (Display.formed wf 0) _
  let lift : ((x : X) → Y x) → ((x : ULift.{w} X) → ULift.{v} (Y x.down)) :=
    fun s x => ⟨s x.down⟩
  exact (Display.product 0 _).along lift ⟨fun t x => (t ⟨x⟩).down,
    fun _ => rfl, fun _ => rfl⟩

end Instance
end
end RSTT.OpenSemantics.Graph
