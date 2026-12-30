import TaggedFamilies.Operations
import Diagrams.Geometry.Separation
import Diagrams.Geometry.Shape

/-!
# Environments for dependent type declarations

Every slot is assigned a display over its parameter telescope. Jointness
uses equality of ordinary components only at already equal fibers, so that
it can be applied from left to right down a dependent telescope.
-/
namespace RSTT.Simplicial.Split.Open
open Ordinary Transfer Transfer.Double Families Geometry
open Tagged (Elem)
noncomputable section
universe u

abbrev Profile := List (Arity sig)
abbrev Stage (n : Nat) := Base theory.bare n
abbrev FamilyAt := Tagged.Ty.{u}

structure Env (B : Stage n) (m : Nat) (X : Double.{u}) where
  pts : Hom X (Geometry.base.{u} B)
  vars : Fin m → Elem X

variable {n m k l : Nat} {B : Stage n} {U : Stage k}
  {X W : Double.{u}} {I : Cube sig} {φ ψ : Shape I}

namespace Env
variable (e : Env B m X)

def extend (A : FamilyAt X) : Env B (m+1) A.total :=
  ⟨e.pts.comp A.projection,Fin.cases A.newest (fun i => (e.vars i).pull A.projection)⟩

def over (ψ : Shape I) : Env (B.over ψ) m (prod X (geo ψ)) :=
  ⟨enter e.pts ψ,fun i => (e.vars i).pull (fst _ _)⟩

def pull (g : Hom W X) : Env B m W :=
  ⟨e.pts.comp g,fun i => (e.vars i).pull g⟩

theorem extend_pull (A : FamilyAt X) (g : Hom W X) :
    (e.extend A).pull (lift A.d.p A.name g) = (e.pull g).extend (A.pull g) := by
  refine congrArg (Env.mk _) (funext fun i => ?_)
  cases i using Fin.cases <;> rfl

theorem over_pull (ψ : Shape I) (g : Hom W X) :
    (e.over ψ).pull (Families.over g (geo ψ)) = (e.pull g).over ψ := rfl

def faceAt (e : Env B m X) (p : Tope sig n) :
    Env (B.add p) m (Geometry.face e.pts p) :=
  ⟨strengthen e.pts p,fun i => (e.vars i).pull (inc e.pts p)⟩


def Joint : Prop :=
  ∀ {W : Double.{u}} {f g : Hom W X}, e.pts.comp f = e.pts.comp g →
    (∀ i, ((e.vars i).pull f).type = ((e.vars i).pull g).type →
      (e.vars i).pull f = (e.vars i).pull g) → f = g

theorem joint_nil (B : Stage n) :
    Joint (Env.mk (B := B) (m := 0) (.id (Geometry.base.{u} B)) Fin.elim0) := fun p _ => p

variable {e}
theorem joint_extend (h : e.Joint) (A : FamilyAt X) : (e.extend A).Joint := by
  intro W f g p q
  have u : A.projection.comp f = A.projection.comp g := h p (fun i => q i.succ)
  apply A.unique u
  apply q 0
  change (A.newest.pull f).type = (A.newest.pull g).type
  rw [Tagged.Elem.type_pull, Tagged.Elem.type_pull, A.newest_type]
  exact congrArg A.pull u

end Env

structure Entry (R : Arity sig) where
  space : Double.{u}
  args : Env (arityBase theory.bare R) R.m space
  joint : args.Joint
  value : TypeOver space

abbrev Table (L : Profile) := ∀ {i : Nat} {R : Arity sig}, L[i]? = some R → Entry.{u} R

def Entry.atMap {R : Arity sig} (a : Entry.{u} R) (i : Nat) (f : Hom X a.space) :
    FamilyAt X := Tagged.Ty.leaf i a.value.d (a.value.name.comp f)

theorem Entry.atMap_pull {R : Arity sig} (a : Entry.{u} R) (i : Nat) (f : Hom X a.space)
    (g : Hom W X) : a.atMap i (f.comp g) = (a.atMap i f).pull g := rfl

abbrev spoke (v : Elem X) : Tagged.Ty v.type.total :=
  Tagged.Ty.identity (v.type.pull v.type.projection)
    (Sec.pull (⟨v.point,rfl⟩ : v.type.Value) v.type.projection) (Sec.var _ _)

abbrev around (e : Env B m X) (v : Elem X) :
    Env B (m+2) ((paths v.d).doubleCtx v.point) :=
  (e.extend v.type).extend (spoke v)

abbrev jResult (v : Elem X) (C : Tagged.Ty (spoke v).total) :=
  Tagged.Ty.pi v.type (Tagged.Ty.pi (spoke v) C)

abbrev zeroPath (v : Elem X) : Elem X :=
  ⟨.identity v.tag,(paths v.d).r.comp v.point⟩

end
end RSTT.Simplicial.Split.Open
