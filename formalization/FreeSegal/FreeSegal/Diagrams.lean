import OpenReedy.Extension
import SegalParameter.Constructors

/-!
# Diagram restriction in the tagged graph

The graph derives the restriction term by opening an extension,
reindexing its body along the inclusion, then abstracting the result
with empty boundary. Forgetting the tag gives the map between powers.
-/
namespace RSTT.Simplicial.Split.FreeSegal
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter
open Parameter.OpenCore
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

variable {L : Profile} {t : Table.{u} L} {n m : Nat}
  {B : Open.Stage n} {X W : Double.{u}} {e : Env B m X}
  {I : Cube sig} {J F : Shape I} {A : FamilyAt X}
  {a : Ty sig n m} {x : Tm sig n m}

/-- Keep the extension tag until the end of the comparison. -/
def diagram (A : FamilyAt X) (F : Shape I) : FamilyAt X :=
  Tagged.Ty.extension (.ofEmpty F)
    (A.pull (fst X (geo F))) (Restriction.noneOn F A.name)

theorem forgetDiagram (A : FamilyAt X) (F : Shape I) :
    (diagram A F).forget = diagrams A.forget F := rfl

theorem diagramPull (A : FamilyAt X) (F : Shape I) (g : Hom W X) :
    diagram (A.pull g) F = (diagram A F).pull g :=
  congrArg (Tagged.Ty.mk (diagram A F).tag) (Restriction.code_pull F _ _ _)

theorem nameDiagram (h : WF B.cube B.faces) (v : Named (@t) e a A) (F : Shape I) :
    Named (@t) e (.diagram F a) (diagram A F) := by
  let T := A.pull (fst X (geo F))
  have r : Move (varMode (@t)) e (e.over F) PSub.weaken Tm.var (fst _ _) :=
    ⟨⟨.enter h F,rfl⟩,fun i => ⟨i,rfl,rfl⟩⟩
  have f := v.action r
  rw [Ty.sub_id] at f
  have d : Holds (B.over (.empty I)) .bot :=
    bySlot (BaseMap.enter (B := B) h (.empty I)).wf .here
  let Z := T.pull (Families.base X (embed (.ofEmpty F)))
  have q : abort d (e.over (.empty I)).pts Z.name = Restriction.noneOn (p := A.d.p) F A.name :=
    Sec.ext (Hom.ext fun z => False.elim z.2.property.2)
  refine Named.ext (.ofEmpty F) f ?_
  have u := Eval.void (t := @t) (e.over (.empty I)) d Z
  rw [q] at u
  exact u

theorem restriction (h : WF B.cube B.faces) (i : Shape.Inclusion theory J F)
    (s : (diagram A F).Value) (p : Eval (@t) e x ((diagram A F).elem s)) :
    ∃ r : (diagram A J).Value, Eval (@t) e (.extLam J x.openSection) ((diagram A J).elem r)
      ∧ r.map = Canonical.openMap i s.map := by
  let b := Restriction.noneOn (p := A.d.p) F A.name
  let T := A.pull (fst X (geo F))
  have k := Ext.openSection h (.ofEmpty F) T b (s := s) p
  have q := Ext.restrict h i k
  let v : Open.Body (.ofEmpty J) (A.pull (fst X (geo J)))
      (Restriction.noneOn (p := A.d.p) J A.name) :=
    ⟨(Extension.openBody (p := T.d.p) (i := embed (.ofEmpty F))
      (a := T.name) (b := b) s).sectionOn.pull (Families.base X (embed i)),
      Sec.ext (Hom.ext fun z => False.elim z.2.property.2)⟩
  exact ⟨_,.extLam (.ofEmpty J) v q,rfl⟩

end
end RSTT.Simplicial.Split.FreeSegal
