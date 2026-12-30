import ModalUniverses.TransportLaw

/-! Lift comparison in a context with a generic base edge and a generic
argument at its source. The labels can be raw typed codes and maps, or
the objects and dependent functions of any interpreted diagram. -/
namespace RSTT.ModalSTT.Directed.Diagram
universe i j k
variable {I : Type i} {M : I → I → Type j} {V : I → Type k}

inductive Term (M : I → I → Type j) (V : I → Type k) : I → Fin 2 → Type (max i j k) where
  | var {a} : V a → Term M V a 0
  | app {a b t} : M a b → Term M V a t → Term M V b t
  | transport {a} : Term M V a 0 → Term M V a 1

inductive Along : {a : I} → Term M V a 0 → Term M V a 1 → Prop where
  | lift {a} (x : Term M V a 0) : Along x (.transport x)
  | map {a b} (f : M a b) {x : Term M V a 0} {y} : Along x y → Along (.app f x) (.app f y)

inductive Path : {a : I} → Term M V a 1 → Term M V a 1 → Prop where
  | unique {a} {x : Term M V a 0} {y z} : Along x y → Along x z → Path y z

theorem natural {a b} (f : M a b) (x : Term M V a 0) :
    Path (.app f (.transport x)) (.transport (.app f x)) :=
  .unique (.map f (.lift x)) (.lift (.app f x))

end RSTT.ModalSTT.Directed.Diagram

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.CodesModel
open RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Double
open RSTT.Simplicial.Transfer.Reedy RSTT.Simplicial.Families RSTT.Simplicial.Split
open RSTT.Simplicial.Transfer.Geometric RSTT.Simplicial.Families.Covariant
open RSTT.Simplicial.UniverseExtension Inverse
open RSTT.ModalSTT RSTT.ModalSTT.Directed
open Lock Rules OpenCodes.Geometry
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
namespace Diagrams
open Diagram
variable {C W V : Double.{u+1}} {a b : Hom C Spaces.{u}}

/-- A function in the context extended by the source display. -/
abbrev Field (a b : Hom C Spaces.{u}) := Sec pointed (b.comp (Sec.drop pointed a))

def apply (k : Field a b) (p : Hom W C) (x : Sec pointed (a.comp p)) :
    Sec pointed (b.comp p) := k.pull (Sec.extend p x)

variable (a) (l : Hom (prod W intervalObject) C)
abbrev face (i : Fin 2) := l.comp (pinAt W i)
abbrev Fiber (i : Fin 2) := Sec pointed (a.comp (face l i))

def data (x : Fiber a l 0) : Hom W Action.initialData :=
  Sec.extend (curry (a.comp l)) ⟨x.map,x.lies.trans (at_curry (a.comp l) 0).symm⟩

def travel (x : Fiber a l 0) : Sec pointed (a.comp l) :=
  ⟨uncurry (Action.chosen.comp (data a l x)), by
    have h : (postAt intervalObject pointed).comp (Action.chosen.comp (data a l x)) =
        curry (a.comp l) := congrArg (fun z => Hom.comp z (data a l x)) Action.over
    exact (congrArg uncurry h).trans (uncurry_curry _)⟩

theorem starts (x : Fiber a l 0) : (travel a l x).pull (pinAt W 0) = x :=
  Sec.ext (congrArg (fun z => Hom.comp z (data a l x)) Action.starts)

def push (x : Fiber a l 0) : Fiber a l 1 := (travel a l x).pull (pinAt W 1)

theorem travel_pull (x : Fiber a l 0) (p : Hom V W) :
    (travel a l x).pull (over p intervalObject) =
      travel a (l.comp (over p intervalObject)) (x.pull p) := by
  have h : (data a l x).comp p = data a (l.comp (over p intervalObject)) (x.pull p) :=
    Hom.ext fun z => Subtype.ext (Prod.ext (Hom.at (curry_pre p (a.comp l)).symm z) rfl)
  exact Sec.ext (congrArg (fun z => uncurry (Action.chosen.comp z)) h)

theorem push_pull (x : Fiber a l 0) (p : Hom V W) :
    (push a l x).pull p = push a (l.comp (over p intervalObject)) (x.pull p) :=
  congrArg (fun z => Sec.pull z (pinAt V 1)) (travel_pull a l x p)

def Follows (x : Fiber a l 0) (y : Fiber a l 1) : Prop :=
  ∃ v : Sec pointed (a.comp l), v.pull (pinAt W 0) = x ∧ v.pull (pinAt W 1) = y

variable {a}
theorem mapped (k : Field a b) {x : Fiber a l 0} {y : Fiber a l 1}
    (h : Follows a l x y) :
    Follows b l (apply k (face l 0) x) (apply k (face l 1) y) := by
  obtain ⟨v,rfl,rfl⟩ := h
  exact ⟨apply k l v,rfl,rfl⟩

theorem unique {x : Fiber a l 0} {y z : Fiber a l 1}
    (h : Follows a l x y) (j : Follows a l x z) :
    Nonempty (Pointed.Relative (a.comp (face l 1)) y.map z.map) := by
  obtain ⟨v,s,t⟩ := h
  obtain ⟨w,p,q⟩ := j
  have e (d : Sec pointed (a.comp l)) (i : Fin 2) (u : Fiber a l i)
      (b : d.pull (pinAt W i) = u) : (atEnd _ i).comp (curry d.map) = u.map :=
    (at_curry _ _).trans (congrArg Sec.map b)
  have c := Pointed.compare (l:=curry (a.comp l)) (r:=curry v.map) (s:=curry w.map)
    (congrArg curry v.lies) (congrArg curry w.lies)
    ((e v _ _ s).trans (e w _ _ p).symm)
  rw [at_curry,e v _ _ t,e w _ _ q] at c
  exact c
end Diagrams
end
end RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.CodesModel
