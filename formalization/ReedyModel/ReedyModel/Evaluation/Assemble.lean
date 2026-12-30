import ReedyModel.Evaluation.Domains

/-!
# Canonical mixed coordinates from a term evaluation graph

Only the term graph is an input. Each type name, environment and
substitution action is constructed, with equality independent of
the choices made when selecting totality witnesses.
-/
namespace RSTT.Simplicial.Split.Geometry
open Ordinary Descent Descent.Coordinates Classifying Transfer Transfer.Double
noncomputable section
universe u
variable {n m : Nat} {B : Base theory.bare n} {X : Double.{u}} {e : Assignment B m X}
  {R : Evaluation.{u}} {x : Tm sig n m} {v w : Element admissible X}

theorem Reads.unique (h : Functional R) (a : Reads R e x v) (b : Reads R e x w)
    (u : Presented v.type) (c : v.type = w.type) : v = w := by
  have k : R e x w.type (v.asValue c) := by
    exact (show ∀ {Y} (t : v.type = Y), R e x Y (v.asValue t) from
      fun t => by cases t; exact a) c
  have p := h (c ▸ u) k b
  exact (v.recover c).symm.trans (congrArg (fun s : w.type.Value =>
    (⟨w.d,s.map⟩ : Element admissible X)) p)

theorem reads_at {T : TypeOver X} {s : T.Value} (r : R e x T s) :
    Reads R e x ⟨T.d,s.map⟩ := by
  have aux (v : Element admissible X) {U : TypeOver X} (t : v.type = U)
      (k : R e x U (v.asValue t)) : Reads R e x v := by
    cases t
    exact k
  refine aux (readValue s).val (readValue s).property ?_
  change R e x T (Split.value (readValue s))
  rw [value_read]
  exact r

variable {Γ Δ : Context theory.bare}

def Env.assignment (E : Env admissible.{u} Γ) : Assignment Γ.base Γ.m E.space :=
  ⟨E.points,E.vars⟩

structure Graph (R : Evaluation.{u}) : Prop extends Laws R where
  total : Total R

namespace Graph
variable (h : Graph R)

def code {E : Env admissible.{u} Γ} (d : Legal R Γ.tel E.assignment) (A : Code Γ) :=
  (Geometry.form h.toLaws h.total d A.ok).choose

theorem named {E : Env admissible.{u} Γ} (d : Legal R Γ.tel E.assignment) (A : Code Γ) :
    Named R E.assignment A.expr (h.code (E := E) d A) :=
  (Geometry.form h.toLaws h.total d A.ok).choose_spec

def sectionOf {E : Env admissible.{u} Γ} (d : Legal R Γ.tel E.assignment)
    (x : Classifying.Value Γ) : (h.code (E := E) d x.code).Value :=
  (h.total d x.ok (h.named (E := E) d x.code)).choose

def term {E : Env admissible.{u} Γ} (d : Legal R Γ.tel E.assignment)
    (x : Classifying.Value Γ) : Element admissible E.space :=
  ⟨(h.code (E := E) d x.code).d,(h.sectionOf (E := E) d x).map⟩

theorem typed {E : Env admissible.{u} Γ} (d : Legal R Γ.tel E.assignment)
    (x : Classifying.Value Γ) : (h.term (E := E) d x).type = h.code (E := E) d x.code :=
  congrArg (Family.mk _) (h.sectionOf (E := E) d x).lies

theorem reads {E : Env admissible.{u} Γ} (d : Legal R Γ.tel E.assignment)
    (x : Classifying.Value Γ) : Reads R E.assignment x.expr (h.term (E := E) d x) :=
  reads_at (h.total d x.ok (h.named (E := E) d x.code)).choose_spec

def reader : Reader admissible.{u} where
  valid {X} E := Legal R X.tel E.assignment
  root _ _ := fun i => Fin.elim0 i
  form {X E} d A := h.code (Γ := X) (E := E) d A
  extend {X E} d A := h.snoc X.wf.wf d (h.named (Γ := X) (E := E) d A)
  read {X E} d x := h.term (Γ := X) (E := E) d x
  var := by
    intro X E d i
    exact Reads.unique h.unique (h.reads (E := E) d (slot X i)) (h.var E.assignment i)
      (by rw [h.typed]; exact (h.named (E := E) d _).presented)
      ((h.typed (E := E) d _).trans ((h.named (E := E) d _).unique h.unique (d i)))

abbrev atEnv (Γ : Context theory.bare) := (h.reader.env Γ).assignment

theorem typeName (A : Code Γ) :
    Named R (h.atEnv Γ) A.expr (h.reader.typeAt A) :=
  h.named (E := h.reader.env Γ) (h.reader.assemble Γ.wf).property A

theorem valueType (x : Classifying.Value Γ) :
    (h.reader.termAt x).type = h.reader.typeAt x.code :=
  h.typed (E := h.reader.env Γ) (h.reader.assemble Γ.wf).property x

theorem presented (x : Classifying.Value Γ) : Presented (h.reader.termAt x).type := by
  rw [h.valueType]
  exact (h.typeName _).presented

theorem valueRead (x : Classifying.Value Γ) :
    Reads R (h.atEnv Γ) x.expr (h.reader.termAt x) :=
  h.reads (E := h.reader.env Γ) (h.reader.assemble Γ.wf).property x

theorem independent : h.reader.coords.TreeIndependent where
  tyRaw := by
    intro X A C e
    exact Named.unique h.unique (h.typeName A) (e.symm ▸ h.typeName C)
  tmRaw := by
    intro X x y p q
    have a := h.valueRead y
    rw [← p] at a
    apply Reads.unique h.unique (h.valueRead x) a (h.presented x)
    rw [h.valueType,h.valueType]
    have b : y.code.expr = x.code.expr := q.symm
    have t := h.typeName y.code
    rw [b] at t
    exact Named.unique h.unique (h.typeName x.code) t

theorem move (f : Classifying.Arrow Δ Γ) {g}
    (j : h.reader.coords.Inputs f g) :
    Move R (h.atEnv Γ) (h.atEnv Δ) f.map.points f.map.terms g := by
  constructor
  · exact ⟨f.ok.base,congrArg (fun a => (Families.snd terminal.{u} (Families.points Γ.base)).comp a) j.points⟩
  · intro i
    obtain ⟨y,p,_,t⟩ := j.vars i
    have d := h.valueRead y
    rw [p] at d
    change Element.pull (h.reader.termAt (slot Γ i)) g = h.reader.termAt y at t
    erw [h.reader.slot_eq] at t
    change Reads R (h.atEnv Δ) _ ((h.reader.env Γ).vars i |>.pull g)
    erw [t]
    exact d

theorem types (f : Classifying.Arrow Δ Γ) {g} (j : h.reader.coords.Inputs f g) :
    h.reader.coords.TracksTypes f g := by
  intro A
  refine ⟨A.pull f,rfl,?_⟩
  exact Named.unique h.unique
    ((h.typeName A).substitute h.toWeakening h.sub (h.move f j)) (h.typeName (A.pull f))

theorem terms (f : Classifying.Arrow Δ Γ) {g} (j : h.reader.coords.Inputs f g) :
    h.reader.coords.Tracks f g := by
  intro x
  refine ⟨x.pull f,rfl,rfl,?_⟩
  have p : Reads R (h.atEnv Δ) (x.pull f).expr ((h.reader.termAt x).pull g) :=
    h.sub (h.move f j) (h.valueRead x)
  refine Reads.unique h.unique p (h.valueRead (x.pull f)) ((h.presented x).pull g) ?_
  change Family.pull (h.reader.termAt x).type g = (h.reader.termAt (x.pull f)).type
  rw [h.valueType,h.valueType]
  exact h.independent.pullType (h.types f j) x.code

theorem basic : h.reader.coords.Basic :=
  (h.reader.witness (fun x => ⟨x.code,rfl,h.valueType x⟩) h.types h.terms).basic h.independent

end Graph
end
end RSTT.Simplicial.Split.Geometry
