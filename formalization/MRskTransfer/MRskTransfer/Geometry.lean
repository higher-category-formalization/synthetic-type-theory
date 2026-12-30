import RezkGeometry.Wall
import ArrowColumns.Comparison

/-!
# Interpreting a checked directed loop

The section and both of its endpoints are obtained from typing alone.
A judgmental equality with the identity is needed only for the computation.
The final comparison uses the fixed-source arrows of the given bisimplicial set.
-/

namespace MRsk.Geometry
open RSTT RSTT.Ordinary RSTT.Simplicial RSTT.Simplicial.Split
open Transfer Transfer.Double Transfer.Reedy Families Open Parameter Pasting
open LeanFormalizations.CompleteSegalSpaces

noncomputable section
universe u v w

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

abbrev context : Ctx sig 0 1 := Ctx.nil.snoc Free.X
abbrev carrier : Ty sig 0 1 := Free.X.sub TSub.shift
abbrev arg : Tm sig 0 1 := .var 0
abbrev loop := Segal.hom carrier arg arg

def argument : HasType Classified.B context arg carrier :=
  (show IsType Classified.B .nil Free.X from Free.formation).newest

variable {X W : Double.{u}} (h : IsReedyFibrant (obj X))

section Probe
variable (a : Hom W X)

private abbrev emptyEnv (W : Double.{u}) : Env (stage Classified.B) 0 W :=
  ⟨Free.empty.comp (Split.forget W), Fin.elim0⟩

/-- Supply the single variable by an arbitrary generalized point of X. -/
def environment : Env (stage Classified.B) 1 W :=
  External.supply (T := Classified.T h W) (emptyEnv W) ⟨a,rfl⟩

theorem legal : Legal (@(Classified.model h).table) context (environment h a) :=
  External.extendInput (M := Classified.model h) WF.nil
    (show Legal (@(Classified.model h).table) .nil (emptyEnv W) from fun i => Fin.elim0 i)
    (Classified.tag h (emptyEnv W) Point.var Tm.var) ⟨a,rfl⟩

theorem supplied : Classified.Vertex h (environment h a) 0 a := rfl

theorem loopName : Named (@(Classified.model h).table) (environment h a) loop
    (Classified.edge h a a) :=
  Classified.lineName h (legal h a) argument argument (supplied h a) (supplied h a)

variable {f : Tm sig 0 1} (d : HasType Classified.B context f loop)

include d in
/-- Apply the open soundness theorem to the supplied derivation, then identify
the resulting type with the extension having the two prescribed endpoints. -/
theorem existsSection :
    ∃ s : (Classified.edge h a a).Value, Eval (@(Classified.model h).table)
      (environment h a) f ((Classified.edge h a a).elem s) := by
  let M := Classified.model h
  obtain ⟨v,t,r⟩ := (Open.openTerm M.valid M.ok d (legal h a)).exists
  exact Reads.atName (Reads.ofEval t r) WF.nil d.regular.out (loopName h a)

def readSection : (Classified.edge h a a).Value :=
  (existsSection h a d).choose

theorem readSection_eval :
    Eval (@(Classified.model h).table) (environment h a) f
      ((Classified.edge h a a).elem (readSection h a d)) :=
  (existsSection h a d).choose_spec

def readLine : Pasting.Path W X := uncurry (readSection h a d).map

theorem readLine_eval : Classified.LineTerm h (environment h a) f (readLine h a d) :=
  Ext.openSection WF.nil endIn (Classified.T h (prod W Line)) ⟨Pasting.ends a a,rfl⟩
    (readSection_eval h a d)

theorem readLine_endpoints :
    src (readLine h a d) = a ∧ tgt (readLine h a d) = a := by
  have b := (Extension.classify (p := (Classified.T h (prod W Line)).d.p)
    (i := endsIn) (a := (Classified.T h (prod W Line)).name)
    (b := ⟨Pasting.ends a a,rfl⟩) (readSection h a d).map).mp (readSection h a d).lies
  exact (Pasting.endpoints a a (.id W) (readLine h a d)).mp b.2

/-- A checked equality identifies the two readings in the same family. -/
theorem readSection_congr {g : Tm sig 0 1} (d' : HasType Classified.B context g loop)
    (j : TmEq Classified.B context f g loop) :
    readSection h a d = readSection h a d' := by
  obtain ⟨s,r,t⟩ := Agrees.atName (((Classified.model h).result j).2 (legal h a))
    WF.nil d.regular.out (loopName h a)
  exact (Eval.values (readSection_eval h a d) r WF.nil d).trans
    (Eval.values t (readSection_eval h a d') WF.nil d')

theorem readLine_eq (j : TmEq Classified.B context f (Segal.identity arg) loop) :
    readLine h a d = a.comp (fst W Line) := by
  let i := (Segal.idEdge argument).arrow
  have eq : readLine h a d = readLine h a i :=
    congrArg (fun s : (Classified.edge h a a).Value => uncurry s.map)
      (readSection_congr h a d i j)
  have r := readLine_eval h a i
  have t := Classified.idLine h (legal h a) argument (supplied h a)
  exact eq.trans (External.Lines.proj (k := (Classified.T h (prod W Line)).tag)
    (r.agree t i.openSection.regular.ctx.wf rfl i.openSection))

end Probe

open ArrowColumns
open LeanFormalizations.CompleteSegalSpaces.YonedaArrowComparison

section Vertex
variable (a : Hom terminal X) {f : Tm sig 0 1} (d : HasType Classified.B context f loop)

/-- Restriction to the rectangular test uses the source endpoint of the
interpreted section. This construction applies to every well-typed loop. -/
def based : Based a (Test 0 0) :=
  ⟨(readLine h a d).comp (over (Split.forget (Test 0 0)) Line),
    congrArg (fun p => Hom.comp p (Split.forget (Test 0 0))) (readLine_endpoints h a d).1⟩

def readVertex : FiberCell a 0 0 := toFiber a 0 0 (based h a d)

theorem readVertex_eq (j : TmEq Classified.B context f (Segal.identity arg) loop) :
    readVertex h a d = vertexMapEquiv _ (constantArrowPoint (obj X) (vertex a)) := by
  apply read_injective a 0 0
  rw [readVertex, read_to, read_identity]
  change toCylinder ((readLine h a d).comp (over (Split.forget (Test 0 0)) Line)) = _
  rw [readLine_eq h a d j]
  exact constant_form a

end Vertex

/-! Change presentation once so consumers can use a native HCFP vertex. -/
open CategoryTheory

private abbrev PointAt (Y : BisimplicialSet.{u}) (a : Vertex Y) :=
  vertexObject ⟶ arrows Y a

private abbrev Points (Y : BisimplicialSet.{u}) :=
  IsReedyFibrant Y → (a : Vertex Y) → PointAt Y a

private theorem transport_value {α : Type v} (P : α → Type w) (z : ∀ x, P x)
    {x y : α} (e : x = y) {p : P x} (q : p = z x) : cast (congrArg P e) p = z y := by
  subst y
  exact q

variable {f : Tm sig 0 1}

private def points (X : Double.{u}) (d : HasType Classified.B context f loop) :
    Points (obj X) := fun h a =>
  cast (congrArg (PointAt (obj X)) (External.Native.at_vertex a))
    ((vertexMapEquiv _).symm (readVertex h (External.Native.toPoint a) d))

/-- The actual HCFP point obtained by interpreting the given derivation. -/
def readHCFP {Y : BisimplicialSet.{u}} (h : IsReedyFibrant Y) (a : Vertex Y)
    (d : HasType Classified.B context f loop) : vertexObject ⟶ arrows Y a :=
  (cast (congrArg Points (External.Native.presented Y)) (points (dataOf Y) d)) h a

theorem readHCFP_eq {Y : BisimplicialSet.{u}} (h : IsReedyFibrant Y) (a : Vertex Y)
    (d : HasType Classified.B context f loop)
    (j : TmEq Classified.B context f (Segal.identity arg) loop) :
    readHCFP h a d = constantArrowPoint Y a := by
  have eq : points (dataOf Y) d = fun _ b => constantArrowPoint _ b := by
    funext k b
    apply transport_value (PointAt _) (constantArrowPoint _) (External.Native.at_vertex b)
    apply (vertexMapEquiv _).injective
    rw [Equiv.apply_symm_apply]
    exact readVertex_eq k (External.Native.toPoint b) d j
  have e := transport_value Points (fun Z _ => constantArrowPoint Z) (External.Native.presented Y) eq
  exact congrFun (congrFun e h) a

end
end MRsk.Geometry
