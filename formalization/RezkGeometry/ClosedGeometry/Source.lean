import ClosedGeometry.Fields

/-! Identification of the actual source test in a closed context. -/
namespace RSTT.Simplicial.Split.ClosedGeometry
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
open Parameter.Pasting
open Classified (Edges fits wall_iff bottomFace sideFace longFace)
open Binder
variable {W V : Double.{u}} (h : FamilyAt terminal.{u})

open Classified (B root)
open RSTT.RezkComparison RSTT.RezkComparison.Fillers
open External
variable {E : Double.{u}} {w : IsReedyFibrant (obj E)}

abbrev envX := root.extend h
abbrev envY := (envX h).extend (ys h)
abbrev envF := (envY h).extend (lines h)
abbrev cx (A : Ty sig 0 0) : Ctx sig 0 1 := Ctx.nil.snoc A
abbrev cy (A : Ty sig 0 0) := (cx A).snoc (A.sub TSub.shift)
abbrev cf (A : Ty sig 0 0) := (cy A).snoc (outgoing (A.sub TSub.shift) (.var 0))
abbrev aY (A : Ty sig 0 0) := (A.sub TSub.shift).sub TSub.shift

variable {A : Ty sig 0 0} (t : IsType B .nil A)
  (N : Named (@(Classified.model w).table) root A h)

def tX (t : IsType B .nil A) : HasType B (cy A) (.var 1) (aY A) := t.newest.wk (t.wk t)
def tY (t : IsType B .nil A) : HasType B (cy A) (.var 0) (aY A) := (t.wk t).newest
def arrowInput (t : IsType B .nil A) : Segal.Edge B (cf A) ((aY A).sub TSub.shift) (.var 2) (.var 1) (.var 0) :=
  let u := homForm (tX t) (tY t)
  ⟨(tX t).wk u,(tY t).wk u,by have v := u.newest; rw [hom_sub] at v; exact v⟩

include N in
theorem legalY : Legal (@(Classified.model w).table) (cy A) (envY h) := by
  have l : Legal (@(Classified.model w).table) .nil root := fun i => Fin.elim0 i
  exact (l.snoc WF.nil N).snoc WF.nil (N.shift WF.nil h)

include t N in
theorem nameF : Named (@(Classified.model w).table) (envY h)
    (outgoing (A.sub TSub.shift) (.var 0)) (lines h) :=
  lineName h ((N.shift WF.nil h).shift WF.nil (ys h)) (legalY h N) (tX t) (tY t)
    (Vertex.wk h (Z:=ys h) (show Vertex h (envX h) 0 (.id h.total) from rfl))
    (newest h (envX h))

include t N in
theorem nameData : Named (@(Classified.model w).table) (envF h)
    (data ((aY A).sub TSub.shift) (.var 2) (.var 1) (.var 0)) (choices h) := by
  refine bothName h (generic h) (((N.shift WF.nil h).shift WF.nil (ys h)).shift WF.nil (lines h))
    ((legalY h N).snoc WF.nil (nameF h t N)) (arrowInput t) ?_ ?_ ?_
  · exact Vertex.wk h (Z:=lines h) (Vertex.wk h (Z:=ys h)
      (show Vertex h (envX h) 0 (.id h.total) from rfl))
  · exact Vertex.wk h (Z:=lines h) (newest h (envX h))
  · exact congrArg (Tagged.Elem.mk (lines h).tag) (curry_uncurry _).symm

include t N in
theorem nameSource : Named (@(Classified.model w).table) (envX h)
    (source (A.sub TSub.shift) (.var 0)) (overX h) :=
  .sigma (N.shift WF.nil h) (.sigma (nameF h t N) (nameData h t N))

end
end RSTT.Simplicial.Split.ClosedGeometry
