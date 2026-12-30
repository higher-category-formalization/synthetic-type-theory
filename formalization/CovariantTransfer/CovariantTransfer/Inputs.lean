import FreeSegal.Families
import OpenReedy.Relative
import Foundation.RSTT.Simplicial.Covariant.Covariance

/-! A split assignment in which the second declaration is literally p
named by the newest variable. This avoids transport along repeated
choices of representatives for the generic argument context. -/
namespace RSTT.Simplicial.Split.External
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

abbrev slots := FreeSegal.Dependent.slots
abbrev arity := FreeSegal.Dependent.arity
abbrev nilStage := arityBase theory.bare Free.slot
abbrev ground := arityBase (language slots) Free.slot
abbrev carrier := Free.X
abbrev coeff : Ty sig 0 1 := .symbol 1 Point.var Tm.var

def carrierForm : IsType ground .nil carrier :=
  .symbolF (D := Free.slot) rfl (.nil WF.nil) (.id WF.nil) (fun j => Fin.elim0 j)

def valid : (language slots).Valid := .snoc Free.valid FreeSegal.Dependent.context

def coeffForm : IsType ground (.snoc .nil carrier) coeff :=
  Ordinary.generic valid (D := arity) (i := 1) rfl

def emptyAt (W : Double.{u}) : Env nilStage 0 W :=
  ⟨Free.empty.comp (Split.forget W),Fin.elim0⟩

structure Input where
  X : Double.{u}
  E : Double.{u}
  h : IsReedyFibrant (obj X)
  p : Hom E X
  hp : Fib p

namespace Input
variable (I : Input.{u}) {W : Double.{u}} {n m} {B : Open.Stage n}

abbrev baseTy (W : Double.{u}) : FamilyAt W :=
  Tagged.Ty.leaf 0 (constant I.h).d (Split.forget W)

abbrev display : Display admissible := ⟨I.X,I.E,I.p,I.hp⟩
abbrev atMap (x : Hom W I.X) : FamilyAt W := Tagged.Ty.leaf 1 I.display x

abbrev firstTy := I.baseTy (Geometry.base nilStage)

theorem firstBuilt : Built (@Model.table _ (FreeSegal.reader I.h)) nilStage arity.tel
    ((Open.empty nilStage).extend I.firstTy) := by
  refine .snoc .nil ?_
  have h : (FreeSegal.reader I.h).table Free.found = FreeSegal.entry I.h :=
    Table.snoc_last Table.empty (FreeSegal.entry I.h)
  exact Named.fromEntry (t := @Model.table _ (FreeSegal.reader I.h)) Free.found h
    (ρ := Point.var) (σ := Tm.var) (g := .id _) ⟨.id WF.nil,rfl⟩ (fun i => Fin.elim0 i)

def second : Entry.{u} arity :=
  I.firstBuilt.entry (R := arity) ⟨I.display,I.firstTy.newest.point⟩

def model : Open.Model.{u} slots :=
  ⟨valid,Table.snoc (@Model.table _ (FreeSegal.reader I.h)) I.second,
    Admissible.append (FreeSegal.reader I.h).ok I.second I.firstBuilt⟩

theorem firstEq : I.model.table (Table.keep arity Free.found) = FreeSegal.entry I.h :=
  (Table.snoc_keep (@Model.table _ (FreeSegal.reader I.h)) I.second Free.found).trans
    (Table.snoc_last Table.empty (FreeSegal.entry I.h))

theorem secondEq : I.model.table (Table.last [Free.slot] arity) = I.second :=
  Table.snoc_last (@Model.table _ (FreeSegal.reader I.h)) I.second

theorem goes (e : Env B m W) (r : PSub sig 0 n) (b : WF B.cube B.faces)
    {U : Double.{u}} (d : Env nilStage k U) (g : Hom W U) : Goes d e r g := by
  refine ⟨⟨fun i => Fin.elim0 i,b,fun _ a => nomatch a⟩,?_⟩
  exact Hom.ext fun _ => Subtype.ext (funext fun i => Fin.elim0 i)

theorem baseName (e : Env B m W) (r : PSub sig 0 n) (a : TSub sig n 0 m)
    (b : WF B.cube B.faces) :
    Named (@I.model.table) e (.symbol 0 r a) (I.baseTy W) :=
  Named.fromEntry (t := @I.model.table) (Table.keep arity Free.found) I.firstEq
    (ρ := r) (σ := a) (g := Free.empty.comp (Split.forget W))
    (goes e r b _ _) (fun i => Fin.elim0 i)

theorem familyName (e : Env B m W) (r : PSub sig 0 n) (a : TSub sig n 1 m)
    (b : WF B.cube B.faces) (x : (I.baseTy W).Value)
    (z : Eval (@I.model.table) e (a 0) ((I.baseTy W).elem x)) :
    Named (@I.model.table) e (.symbol 1 r a) (I.atMap x.map) := by
  let g := Sec.extend (Free.empty.comp (Split.forget W)) (p := I.firstTy.d.p)
    (a := I.firstTy.name) x
  refine Named.fromEntry (t := @I.model.table) (Table.last [Free.slot] arity) I.secondEq
    (ρ := r) (σ := a) (g := g) (goes e r b _ _) ?_
  intro i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact z

end Input

end
end RSTT.Simplicial.Split.External
