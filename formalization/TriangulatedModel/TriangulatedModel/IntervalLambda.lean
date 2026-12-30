import TriangulatedModel.IntervalEquations
import TriangulatedModel.RussellMotive

/-!
# Curried interval operations and the set and apartness witnesses

Each entry is a term of an actual family. The family and its section
are retained together so that further binders can be added uniformly.
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] kanQuillenModelCategory


namespace A2
variable {X Y : Cubes.{u}}


structure Term (X : Cubes.{u}) where
  type : Family X
  term : type.Value

def bind (B : Family X) (t : Term B.total) : Term X :=
  ⟨B.pi t.type,B.lam t.type t.term⟩

def path (i j : X ⟶ interval) (e : i = j) : Term X := ⟨Id i j,proof i j e⟩

abbrev first (X : Cubes.{u}) := (I X).total
abbrev second (X : Cubes.{u}) := first (first X)
abbrev third (X : Cubes.{u}) := first (second X)

abbrev topVar (X : Cubes.{u}) : first X ⟶ interval := (I X).coord
abbrev left (X : Cubes.{u}) : second X ⟶ interval := (I (first X)).projection ≫ topVar X
abbrev right (X : Cubes.{u}) : second X ⟶ interval := topVar _
abbrev before (X : Cubes.{u}) : third X ⟶ interval := (I (second X)).projection ≫ left X
abbrev nextTo (X : Cubes.{u}) : third X ⟶ interval := (I (second X)).projection ≫ right X

def two (t : Term (second X)) : Term X := bind (I X) (bind (I _) t)
def three (t : Term (third X)) : Term X := two (bind (I _) t)

abbrev opType (X : Cubes.{u}) := (I X).pi ((I (first X)).pi (I (second X)))
def curry (g : second X ⟶ interval) : (opType X).Value :=
  (I X).lam _ ((I (first X)).lam _ (value g))

abbrev infimum (X : Cubes.{u}) := curry (meet (left X) (right X))
abbrev supremum (X : Cubes.{u}) := curry (join (left X) (right X))

def apply (t : (opType X).Value) (i j : X ⟶ interval) : X ⟶ interval :=
  (I X).graph (value i) ≫
    (I (first X)).graph (value ((I X).projection ≫ j)) ≫
      ((I (first X)).body (I _) ((I X).body _ t)).val

theorem beta (g : second X ⟶ interval) (i j : X ⟶ interval) :
    apply (curry g) i j =
      (I X).graph (value i) ≫ (I (first X)).graph (value ((I X).projection ≫ j)) ≫ g := by
  rw [apply,curry,Family.beta,Family.beta]
  rfl

theorem meet_beta (i j : X ⟶ interval) : apply (infimum X) i j = meet i j := by
  rw [infimum,beta,meet_pull,meet_pull,left,right,topVar,topVar,Family.graph_projection_assoc,
    Family.graph_coord,Family.graph_coord]
  change meet i ((I X).graph (value i) ≫ (I X).projection ≫ j) = _
  rw [Family.graph_projection_assoc]

theorem join_beta (i j : X ⟶ interval) : apply (supremum X) i j = join i j := by
  rw [supremum,beta,join_pull,join_pull,left,right,topVar,topVar,Family.graph_projection_assoc,
    Family.graph_coord,Family.graph_coord]
  change join i ((I X).graph (value i) ≫ (I X).projection ≫ j) = _
  rw [Family.graph_projection_assoc]

def irrel (D : Family X) (h : Mono D.d.p) : Term X := by
  let p := substitute D.var D.again.projection
  let q := D.again.var
  have e : p = q := Subtype.ext ((cancel_mono D.d.p).mp (p.2.trans q.2.symm))
  refine bind D (bind D.again ⟨D.again.again.identity p q,?_⟩)
  rw [e]
  exact D.again.again.refl _

theorem id_mono : Mono axis.{u}.identity.p := by
  have h : Mono (Identity.eval axis.{u}.p ≫ Identity.left axis.p) :=
    SetPaths.mono (S := Interval.names) (terminal.from _)
  exact mono_of_mono (Identity.eval axis.p) (Identity.left axis.p)

def isSet (X : Cubes.{u}) : Term X :=
  two (irrel (Id (left X) (right X)) id_mono)

def orderUnique (X : Cubes.{u}) : Term X :=
  two (irrel (Le (left X) (right X)) id_mono)

theorem id_pull (i j : X ⟶ interval) (f : Y ⟶ X) :
    Id (f ≫ i) (f ≫ j) = (Id i j).pull f :=
  (I X).identity_pull (value i) (value j) f

theorem le_pull (i j : X ⟶ interval) (f : Y ⟶ X) :
    Le (f ≫ i) (f ≫ j) = (Le i j).pull f :=
  id_pull (meet i j) i f

def apartTerm (X : Cubes.{u}) : Term X :=
  let D := Id (lo X) (hi X)
  let p : (Id (lo D.total) (hi D.total)).Value := ⟨D.coord,D.square.w.trans
    (eq_of_heq (Family.mk.inj (id_pull (lo X) (hi X) D.projection)).2).symm⟩
  bind D ⟨empty D.total,apart p⟩

def impossible (X : Cubes.{u+1}) : Term X :=
  let E := empty X
  let A := E.classifiers
  let B := (empty A.total).classifierValue
    ⟨A.coord,by
      have h : (empty A.total).classifiers = A.pull A.projection := by
        have k : empty A.total = E.pull A.projection := congrArg (Family.mk emptyDisplay)
          (terminalIsTerminal.hom_ext _ _)
        rw [k,Family.classifiers_pull]
      exact A.square.w.trans (eq_of_heq (Family.mk.inj h).2).symm⟩
  let z : (empty (empty A.total).total).Value :=
    ⟨(empty A.total).coord,terminalIsTerminal.hom_ext _ _⟩
  bind A (bind (empty _) ⟨B,emptyElim z B⟩)

end A2
end RSTT.Triangulated.Context
