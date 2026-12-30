import Diagrams.Split.Pairs
import Foundation.Semantics.Comprehension

/-!
# Local universes as a split category with families

The admissibility predicate acts on displays. An element of a type
is a lift of the name. Typed terms remember their display even when
the names of the underlying total objects coincide.
-/
namespace RSTT.Simplicial.Split
open Transfer Double Families Semantics
universe u

abbrev Rule := ∀ {E V : Double.{u}}, Hom E V → Prop

structure Display (R : Rule.{u}) where
  V : Double.{u}
  E : Double.{u}
  p : Hom E V
  ok : R p

def terminal : Double.{u} where
  level _ _ := PUnit
  pull _ _ _ := PUnit.unit
  id x := by cases x; rfl
  comp _ _ _ _ _ := rfl

def forget (X : Double.{u}) : Hom X terminal.{u} :=
  ⟨fun _ => PUnit.unit, fun _ _ _ => rfl⟩

variable {R : Rule.{u}} {X W : Double.{u}}

structure Family (R : Rule.{u}) (X : Double.{u}) where
  d : Display R
  name : Hom X d.V

structure Element (R : Rule.{u}) (X : Double.{u}) where
  d : Display R
  point : Hom X d.E

abbrev Family.Value (A : Family R X) := Sec A.d.p A.name
abbrev Family.total (A : Family R X) := Sec.context A.d.p A.name
abbrev Family.projection (A : Family R X) := Sec.drop A.d.p A.name

def Family.pull (A : Family R X) (f : Hom W X) : Family R W := ⟨A.d, A.name.comp f⟩
def Element.pull (a : Element R X) (f : Hom W X) : Element R W := ⟨a.d, a.point.comp f⟩
def Element.type (a : Element R X) : Family R X := ⟨a.d,a.d.p.comp a.point⟩

def Family.newest (A : Family R X) : Element R A.total :=
  ⟨A.d,(Sec.var A.d.p A.name).map⟩

def Element.asValue (t : Element R X) {A : Family R X} (e : t.type = A) : A.Value := by
  subst A
  exact ⟨t.point,rfl⟩

theorem Element.recover (t : Element R X) {A : Family R X} (e : t.type = A) :
    (⟨A.d,(t.asValue e).map⟩ : Element R X) = t := by
  subst A; rfl

theorem Family.unique (A : Family R X) {f g : Hom W A.total}
    (s : A.projection.comp f = A.projection.comp g)
    (t : A.newest.pull f = A.newest.pull g) : f = g := by
  have h : (Sec.var A.d.p A.name).map.comp f = (Sec.var A.d.p A.name).map.comp g :=
    (Element.mk.inj t).2 |> eq_of_heq
  exact Hom.ext fun z => Subtype.ext (Prod.ext (Hom.at s z) (Hom.at h z))

def split (R : Rule.{u}) : CwF where
  Con := Double.{u}
  Hom := Hom
  id := .id
  comp := Hom.comp
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  empty := terminal
  drop := forget
  drop_unique _ := Hom.ext fun _ => (show ∀ a b : PUnit.{u+1}, a = b from fun _ _ => Subsingleton.elim _ _) _ _
  Ty := Family R
  Tm := Element R
  tp := Element.type
  subTy := Family.pull
  subTm := Element.pull
  subTy_id _ := rfl
  subTm_id _ := rfl
  subTy_comp _ _ _ := rfl
  subTm_comp _ _ _ := rfl
  tp_subTm _ _ := rfl
  extend := Family.total
  p := Family.projection
  q := Family.newest
  tp_q A := congrArg (Family.mk A.d) (Sec.var A.d.p A.name).lies
  pair _ f t h := Sec.extend f (t.asValue h)
  p_pair _ _ _ _ := rfl
  q_pair _ _ t h := t.recover h
  hom_ext := Family.unique

def readValue {A : Family R X} (t : A.Value) : (split R).At A :=
  ⟨⟨A.d,t.map⟩,congrArg (Family.mk A.d) t.lies⟩

def value {A : Family R X} (t : (split R).At A) : A.Value :=
  Element.asValue t.val t.property

theorem read_value {A : Family R X} (t : (split R).At A) : readValue (value t) = t :=
  Subtype.ext (Element.recover t.val t.property)

theorem value_read {A : Family R X} (s : A.Value) : value (readValue s) = s := by
  have h := Element.recover (readValue s).val (readValue s).property
  exact Sec.ext (eq_of_heq (Element.mk.inj h).2)

theorem read_pull {A : Family R X} (t : A.Value) (f : Hom W X) :
    readValue (A := A.pull f) (t.pull f) = (split R).reindex (readValue t) f := rfl

end RSTT.Simplicial.Split
