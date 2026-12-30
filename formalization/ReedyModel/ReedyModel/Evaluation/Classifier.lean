import ReedyModel.Evaluation.Assemble
import ReedyModel.Parameter.Generic

/-!
# Evaluating the classifiers in the generic environment

The formation part of the comparison uses no general preservation of
judgmental equality. The only term computation specific to the open
restriction is abstraction of a diagram on a smaller shape.
-/
namespace RSTT.Simplicial.Split.Geometry.Graph
open Ordinary Descent Classifying Transfer Transfer.Double Families Parameter Parameter.Core
open Coordinates (family sectionAt)
noncomputable section
universe u
variable {R : Evaluation.{u}} (h : Graph R)
  {n m : Nat} {B : Base theory.bare n} {Γ : Ctx sig n m} {A : Ty sig n m}
  {x : Tm sig n m} {I : Cube sig} {J F : Shape I}

theorem generic {X : Context theory.bare} (a : Code X) :
    Canonical.generic h.basic a = (.id (h.reader.typeAt a).total) := by
  apply Family.unique (h.reader.typeAt a)
  · exact Canonical.proj h.basic a
  · have z := Canonical.last h.basic a
    change Element.pull (h.reader.termAt a.last) _ = _ at z
    erw [h.reader.newest] at z
    exact z

theorem binder {X : Context theory.bare} (a : Code X) (C : Code a.snoc) :
    Canonical.bodyType h.basic a (h.reader.typeAt C) = h.reader.typeAt C := by
  unfold Canonical.bodyType
  erw [h.generic]
  rfl

theorem observation (w : WFContext B Γ) (d : IsType B Γ A) (v : HasType B Γ x A) :
    R (h.atEnv (Coordinates.fiber w)) x (h.reader.typeAt (family w d))
      (Canonical.observation h.basic w d v) := by
  have r := h.valueRead (sectionAt w v)
  have k : (h.reader.termAt (sectionAt w v)).type = h.reader.typeAt (family w d) :=
    (h.valueType _).trans (h.independent.tyRaw rfl)
  exact (show ∀ {Y} (t : (h.reader.termAt (sectionAt w v)).type = Y),
      R (h.atEnv (Coordinates.fiber w)) x Y ((h.reader.termAt (sectionAt w v)).asValue t)
    from fun t => by cases t; exact r) k

theorem diagram (w : WFContext B Γ) (d : IsType B Γ A) (F : Shape I) :
    h.reader.typeAt (family w (Diagram.form F d)) = diagrams (h.reader.typeAt (family w d)) F := by
  let e := h.atEnv (Coordinates.fiber w)
  let a := h.reader.typeAt (family w d)
  have p : Named R (e.over F) (A.ps .weaken) (a.pull (fst _ _)) := by
    have k := (h.typeName (family w d)).substitute h.toWeakening h.sub (h.enter w.wf F)
    rw [Ty.sub_id] at k
    exact k
  have v : Legal R Γ e := (h.reader.assemble w).property
  have k := h.boundary w.wf (Shape.Inclusion.ofEmpty F) p
  obtain ⟨b,r⟩ := h.total (h.over w.wf v (.empty I)) (Diagram.form F d).openExt.boundary k
  have t : b = Restriction.noneOn (p := a.d.p) F a.name :=
    Sec.ext (Hom.ext fun z => False.elim z.2.property.2)
  apply Named.unique h.unique (h.typeName (family w (Diagram.form F d)))
  refine Named.ext (.ofEmpty F) p ?_
  exact t ▸ r

/-- Restrict an arbitrary interpreted diagram and abstract its open
section. The equation can be tested using the two extension operations. -/
def Restricts (R : Evaluation.{u}) : Prop :=
  ∀ {n m} {B : Base theory.bare n} {X : Double.{u}} {e : Geometry.Assignment B m X}
    {I : Cube sig} {J F : Shape I} (i : Shape.Inclusion theory J F)
    {x A} (s : (diagrams A F).Value), WF B.cube B.faces → R e x (diagrams A F) s →
    ∃ t : (diagrams A J).Value, R e (.extLam J x.openSection) (diagrams A J) t ∧
      t.map = Canonical.openMap i s.map

theorem constructors (r : Restricts R) : Constructors B h.basic where
  pi := by
    intro m Δ w a b d c
    erw [h.binder (family w d) (family (.snoc w d) c)]
    exact Named.unique h.unique (h.typeName _) (.pi (h.typeName (family w d))
      (h.typeName (family (.snoc w d) c)))
  sigma := by
    intro m Δ w a b d c
    erw [h.binder (family w d) (family (.snoc w d) c)]
    exact Named.unique h.unique (h.typeName _) (.sigma (h.typeName (family w d))
      (h.typeName (family (.snoc w d) c)))
  path := by
    intro m Δ w a x y d s t
    exact Named.unique h.unique (h.typeName (family w (.pathF d s t)))
      (.path (h.typeName (family w d)) (h.observation w d s) (h.observation w d t))
  diagram := by intro m Δ w a d I F; exact h.diagram w d F
  abstractOpen := by
    intro m Δ w a d I J F i f
    let V := family w f
    let A := h.reader.typeAt (family w d)
    let g := (h.reader.typeAt V).projection
    have hF : h.reader.typeAt V = diagrams A F :=
      (h.independent.tyRaw (A := V) (C := family w (Diagram.form F d)) rfl).trans (h.diagram w d F)
    have hf : (h.reader.termAt V.last).type = diagrams (A.pull g) F := by
      erw [h.reader.newest,diagram_pull,← hF]
      exact Split.model.tp_q _
    let s := (h.reader.termAt V.last).asValue hf
    have u : R (h.atEnv V.snoc) V.last.expr (diagrams (A.pull g) F) s := by
      exact (show ∀ {Y} (t : (h.reader.termAt V.last).type = Y),
        R (h.atEnv V.snoc) V.last.expr Y ((h.reader.termAt V.last).asValue t)
        from fun t => by cases t; exact h.valueRead V.last) hf
    refine ⟨s.map, (Element.recover _ hf).symm, ?_⟩
    let y := sectionAt (.snoc w f) (body i d)
    have k : (h.reader.termAt y).type = diagrams (A.pull g) J := by
      have t := h.basic.subTy V.projection (h.basic.computes V.projection) (family w (Diagram.form J d))
      erw [h.basic.projection] at t
      rw [h.valueType,diagram_pull]
      exact (h.independent.tyRaw (A := y.code) (C := (family w (Diagram.form J d)).pull V.projection)
        (by change (Ty.diagram J a).sub TSub.shift = (Ty.ps Point.var (Ty.diagram J a)).sub TSub.shift; rw [Ty.ps_id])).trans
        (t.symm.trans (congrArg (fun z => Family.pull z g) (h.diagram w d J)))
    obtain ⟨t,b,q⟩ := r i s w.wf u
    have z := Reads.unique h.unique (h.valueRead y) (reads_at (T := diagrams (A.pull g) J) (s := t) b)
      (h.presented y) (k.trans (congrArg (Family.mk _) t.lies.symm))
    exact z.trans (congrArg (Element.mk _) q)

end
end RSTT.Simplicial.Split.Geometry.Graph
