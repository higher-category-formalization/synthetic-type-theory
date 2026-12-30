import OpenReedy.Soundness

/-!
# Determinate coordinates

Choose each family in its generic context. The object for an extension is
the chosen pullback of precisely this family, and term readings forget
their tags when entering the ordinary split model.
-/
namespace RSTT.Simplicial.Split.Open
open Ordinary Transfer Transfer.Double Families Geometry
open Tagged (Elem)
noncomputable section
universe u

open Classifying Descent Descent.Coordinates

structure Model (L : Profile) where
  valid : (language L).Valid
  table : Table.{u} L
  ok : Admissible (@table)

namespace Model
variable {L : Profile} (M : Model.{u} L) {Γ Δ : Context (language L)}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem result {n m} {D : Base (language L) n} {G : Ctx sig n m} {z}
    (d : Derivation D G z) : Result (@M.table) D G z := sound M.valid M.ok d

structure Frame (M : Model.{u} L) (Γ : Context (language L)) where
  space : Double.{u}
  env : Env (stage Γ.base) Γ.m space
  built : Built (@M.table) (stage Γ.base) Γ.tel env

def chooseType (e : M.Frame Γ) (A : Code Γ) : FamilyAt e.space :=
  ((M.result A.ok).2 (e.built.legal Γ.wf.wf) :
    ∃ T, Named (@M.table) e.env A.expr T).choose

theorem chosen (e : M.Frame Γ) (A : Code Γ) :
    Named (@M.table) e.env A.expr (M.chooseType e A) :=
  ((M.result A.ok).2 (e.built.legal Γ.wf.wf) :
    ∃ T, Named (@M.table) e.env A.expr T).choose_spec

def assemble {n m} {D : Base (language L) n} {G : Ctx sig n m} (w : WFContext D G) :
    M.Frame (fiber w) :=
  match w with
  | .nil _ => ⟨_,empty _,.nil⟩
  | .snoc v a =>
    let f := assemble v
    ⟨_,_,f.built.snoc (M.chosen f (family v a))⟩

abbrev space (Γ : Context (language L)) := (M.assemble Γ.wf).space
abbrev env (Γ : Context (language L)) := (M.assemble Γ.wf).env

theorem built (Γ : Context (language L)) :
    Built (@M.table) (stage Γ.base) Γ.tel (M.env Γ) := (M.assemble Γ.wf).built

theorem legal (Γ : Context (language L)) :
    Legal (@M.table) Γ.tel (M.env Γ) := (M.built Γ).legal Γ.wf.wf

abbrev typeAt (A : Code Γ) : FamilyAt (M.space Γ) := M.chooseType (M.assemble Γ.wf) A

theorem typeName (A : Code Γ) :
    Named (@M.table) (M.env Γ) A.expr (M.typeAt A) := M.chosen _ A

theorem valueExists (a : Classifying.Value Γ) :
    ∃ v : Elem (M.space Γ), Named (@M.table) (M.env Γ) a.tp v.type ∧
      Eval (@M.table) (M.env Γ) a.expr v :=
  (openTerm M.valid M.ok a.ok (M.legal Γ)).exists

def termAt (a : Classifying.Value Γ) : Elem (M.space Γ) := (M.valueExists a).choose

theorem valueRead (a : Classifying.Value Γ) :
    Eval (@M.table) (M.env Γ) a.expr (M.termAt a) := (M.valueExists a).choose_spec.2

theorem valueType (a : Classifying.Value Γ) : (M.termAt a).type = M.typeAt a.code :=
  (M.valueExists a).choose_spec.1.agree (M.typeName a.code) Γ.wf.wf a.code.ok

def coords : Coordinates (language L) Split.model.{u} where
  base := groundAt L
  obj Γ := M.space Γ
  erase Γ := (M.env Γ).pts
  proj A := (M.typeAt A).projection
  ty A := (M.typeAt A).forget
  val a := (M.termAt a).forget

theorem slot_eq (i : Fin Γ.m) : M.termAt (slot Γ i) = (M.env Γ).vars i := by
  have p := (M.typeName (slot Γ i).code).agree (M.legal Γ i) Γ.wf.wf (slot Γ i).code.ok
  exact (M.valueRead (slot Γ i)).agree (.var _ _) Γ.wf.wf ((M.valueType _).trans p) (slot Γ i).ok

theorem newest (A : Code Γ) : M.termAt A.last = (M.typeAt A).newest :=
  M.slot_eq (Γ := A.snoc) (0 : Fin (Γ.m+1))

theorem older (A : Code Γ) (i : Fin Γ.m) :
    (M.termAt (slot Γ i)).pull (M.typeAt A).projection = M.termAt (slot A.snoc i.succ) := by
  erw [M.slot_eq,M.slot_eq]
  rfl

theorem tyRaw {A C : Code Γ} (p : A.expr = C.expr) : M.typeAt A = M.typeAt C := by
  have k := M.typeName C
  rw [← p] at k
  exact (M.typeName A).agree k Γ.wf.wf A.ok

theorem termCompare {a b : Classifying.Value Γ} (p : a.expr = b.expr) (q : a.tp = b.tp) :
    M.termAt a = M.termAt b := by
  have k := M.valueRead b
  rw [← p] at k
  refine (M.valueRead a).agree k Γ.wf.wf ?_ a.ok
  rw [M.valueType,M.valueType]
  exact M.tyRaw (A := a.code) (C := b.code) q

end Model
end
end RSTT.Simplicial.Split.Open
