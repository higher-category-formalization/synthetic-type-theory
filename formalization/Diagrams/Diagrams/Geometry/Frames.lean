import Diagrams.Geometry.Before
/-!
# Building the telescope of an interpretation

The evaluator acts at admissible environments. The context object, the
variables and the comprehension squares are determined recursively.
No choice of action on context morphisms is required.
-/
namespace RSTT.Simplicial.Split.Geometry
open Ordinary Descent Descent.Coordinates Classifying Transfer Transfer.Double
universe u
variable {R : Rule.{u}} {X Y : Context theory.bare}

structure Env (R : Rule.{u}) (X : Context theory.bare) where
  space : Double.{u}
  points : Hom space (base.{u} X.base)
  vars : Fin X.m → Element R space

def initial (R : Rule.{u}) {n} (B : Base theory.bare n) (w : WF B.cube B.faces) :
    Env R (nilContext B w) := ⟨_,.id _,Fin.elim0⟩

def Env.snoc (E : Env R X) (A : Code X) (C : Family R E.space) : Env R A.snoc where
  space := C.total
  points := E.points.comp C.projection
  vars := Fin.cases C.newest (fun i => (E.vars i).pull C.projection)

structure Reader (R : Rule.{u}) where
  valid : ∀ {X : Context theory.bare}, Env R X → Prop
  root : ∀ {n} (B : Base theory.bare n) (w : WF B.cube B.faces), valid (initial R B w)
  form : ∀ {X} {E : Env R X}, valid E → Code X → Family R E.space
  extend : ∀ {X} {E : Env R X} (h : valid E) (A : Code X), valid (E.snoc A (form h A))
  read : ∀ {X} {E : Env R X}, valid E → Classifying.Value X → Element R E.space
  var : ∀ {X} {E : Env R X} (h : valid E) (i : Fin X.m), read h (slot X i) = E.vars i

namespace Reader
variable (L : Reader R)

def assemble {n m} {B : Base theory.bare n} {Γ : Ctx sig n m} (w : WFContext B Γ) :
    {E : Env R (fiber w) // L.valid E} :=
  match w with
  | .nil t => ⟨initial R _ t,L.root _ t⟩
  | .snoc v a =>
    let e := assemble v
    ⟨_,L.extend e.property (family v a)⟩

abbrev env (X : Context theory.bare) : Env R X := (L.assemble X.wf).val

abbrev typeAt (A : Code X) := L.form (L.assemble X.wf).property A

abbrev termAt (x : Classifying.Value X) := L.read (L.assemble X.wf).property x

def coords : Coordinates theory.bare (Split.split R) where
  base := ground R
  obj X := (L.env X).space
  erase X := (L.env X).points
  proj A := (L.typeAt A).projection
  ty A := L.typeAt A
  val x := L.termAt x

theorem slot_eq (i : Fin X.m) : L.termAt (slot X i) = (L.env X).vars i :=
  L.var _ _

theorem newest (A : Code X) :
    L.termAt A.last = (L.typeAt A).newest :=
  L.slot_eq (X := A.snoc) (0 : Fin (X.m+1))

theorem older (A : Code X) (i : Fin X.m) :
    (L.termAt (slot X i)).pull (L.typeAt A).projection = L.termAt (slot A.snoc i.succ) := by
  erw [L.slot_eq,L.slot_eq]
  rfl

def Typed (L : Reader R) := ∀ {X} (x : Classifying.Value X),
  ∃ A : Code X, A.expr = x.tp ∧ (L.termAt x).type = L.typeAt A

theorem witness (t : L.Typed)
    (ty : ∀ {X Y} (f : Classifying.Arrow Y X) {u}, L.coords.Inputs f u → L.coords.TracksTypes f u)
    (tm : ∀ {X Y} (f : Classifying.Arrow Y X) {u}, L.coords.Inputs f u → L.coords.Tracks f u) :
    L.coords.Witness where
  nil _ _ _ u := ⟨u,rfl,fun _ e => e⟩
  head _ := rfl
  older := L.older
  last A := by
    change Element.type (L.termAt A.last) = (L.typeAt A).pull (L.typeAt A).projection
    erw [L.newest]
    exact (Split.split R).tp_q _
  pair A _ u x h := by
    let C := L.typeAt A
    let M := Split.split R
    refine ⟨M.pair C u x h,M.p_pair C u x h,?_,?_⟩
    · change Element.pull (L.termAt A.last) _ = _
      erw [L.newest]
      exact M.q_pair C u x h
    · intro z a b
      apply M.hom_ext C
      · exact a.trans (M.p_pair C u x h).symm
      · change Element.pull (L.termAt A.last) z = _ at b
        erw [L.newest] at b
        exact b.trans (M.q_pair C u x h).symm
  typed := t
  types := ty
  terms := tm

end Reader
end RSTT.Simplicial.Split.Geometry
