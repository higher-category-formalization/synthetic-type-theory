import TriangulatedModel.SmallPaths
import Foundation.Semantics.Comprehension

/-!
# Split comprehension by local universes

A type consists of an injective fibration over a parameter object and
a map naming the parameters in the current context. Substitution changes
only this map. An element remembers the fibration, so its type and its
substitutions can be compared without any choice of fiber transports.
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context
open Semantics
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
attribute [local instance] kanQuillenModelCategory

structure Display where
  V : Cubes.{u}
  E : Cubes.{u}
  p : E ⟶ V
  fib : Fibration p

attribute [instance] Display.fib

variable {Γ Δ Θ : Cubes.{u}}

structure Family (Γ : Cubes.{u}) where
  d : Display.{u}
  name : Γ ⟶ d.V

structure Element (Γ : Cubes.{u}) where
  d : Display.{u}
  point : Γ ⟶ d.E

def Family.pull (A : Family Γ) (f : Δ ⟶ Γ) : Family Δ := ⟨A.d,f ≫ A.name⟩
def Element.pull (a : Element Γ) (f : Δ ⟶ Γ) : Element Δ := ⟨a.d,f ≫ a.point⟩
def Element.type (a : Element Γ) : Family Γ := ⟨a.d,a.point ≫ a.d.p⟩

abbrev Family.total (A : Family Γ) := pullback A.name A.d.p
abbrev Family.projection (A : Family Γ) : A.total ⟶ Γ := pullback.fst _ _
abbrev Family.coord (A : Family Γ) : A.total ⟶ A.d.E := pullback.snd _ _
def Family.newest (A : Family Γ) : Element A.total := ⟨A.d,A.coord⟩

theorem Family.square (A : Family Γ) : IsPullback A.coord A.projection A.d.p A.name :=
  (IsPullback.of_hasPullback _ _).flip

instance Family.fibration (A : Family Γ) : Fibration A.projection :=
  (fibration_iff _).mpr ((fibrations _).of_isPullback A.square (mem_fibrations _))

theorem Family.total_fibrant (A : Family Γ) [IsFibrant Γ] : IsFibrant A.total :=
  isFibrant_of_fibration A.projection

abbrev Family.Value (A : Family Γ) := { t : Γ ⟶ A.d.E // t ≫ A.d.p = A.name }

def Element.asValue (a : Element Γ) {A : Family Γ} (e : a.type = A) : A.Value := by
  subst A
  exact ⟨a.point,rfl⟩

theorem Element.recover (a : Element Γ) {A : Family Γ} (e : a.type = A) :
    (⟨A.d,(a.asValue e).val⟩ : Element Γ) = a := by
  subst A
  rfl

def Family.pair (A : Family Γ) (f : Δ ⟶ Γ) (a : (A.pull f).Value) : Δ ⟶ A.total :=
  pullback.lift f a.val a.2.symm

@[reassoc] theorem Family.pair_projection (A : Family Γ) (f : Δ ⟶ Γ) (a : (A.pull f).Value) :
    A.pair f a ≫ A.projection = f := pullback.lift_fst _ _ _

@[reassoc] theorem Family.pair_coord (A : Family Γ) (f : Δ ⟶ Γ) (a : (A.pull f).Value) :
    A.pair f a ≫ A.coord = a.val := pullback.lift_snd _ _ _

theorem Family.unique (A : Family Γ) {f g : Δ ⟶ A.total}
    (e : f ≫ A.projection = g ≫ A.projection) (h : A.newest.pull f = A.newest.pull g) :
    f = g :=
  A.square.hom_ext (eq_of_heq (Element.mk.inj h).2) e

def model : CwF where
  Con := Cubes.{u}
  Hom Γ Δ := Γ ⟶ Δ
  id Γ := 𝟙 Γ
  comp f g := g ≫ f
  id_comp := Category.comp_id
  comp_id := Category.id_comp
  assoc f g k := (Category.assoc k g f).symm
  empty := ⊤_ Cubes.{u}
  drop := terminal.from
  drop_unique _ := terminalIsTerminal.hom_ext _ _
  Ty := Family
  Tm := Element
  tp := Element.type
  subTy := Family.pull
  subTm := Element.pull
  subTy_id A := congrArg (Family.mk A.d) (Category.id_comp A.name)
  subTm_id a := congrArg (Element.mk a.d) (Category.id_comp a.point)
  subTy_comp A f g := congrArg (Family.mk A.d) (Category.assoc g f A.name).symm
  subTm_comp a f g := congrArg (Element.mk a.d) (Category.assoc g f a.point).symm
  tp_subTm a f := congrArg (Family.mk a.d) (Category.assoc f a.point a.d.p)
  extend := Family.total
  p := Family.projection
  q := Family.newest
  tp_q A := congrArg (Family.mk A.d) A.square.w
  pair A f a e := A.pair f (a.asValue e)
  p_pair A f _ _ := A.pair_projection f _
  q_pair A f a e := (congrArg (Element.mk A.d) (A.pair_coord f (a.asValue e))).trans
    (a.recover e)
  hom_ext := Family.unique

variable {A : Family Γ}

def term (a : A.Value) : model.At A := ⟨⟨A.d,a.val⟩,congrArg (Family.mk A.d) a.2⟩

def value (a : model.At A) : A.Value := Element.asValue a.val a.2

def values (A : Family Γ) : A.Value ≃ model.At A where
  toFun := term
  invFun := value
  left_inv a := by
    have e := Element.recover (term a).val (term a).2
    exact Subtype.ext (eq_of_heq (Element.mk.inj e).2)
  right_inv a := Subtype.ext (Element.recover a.val a.2)

def substitute (a : A.Value) (f : Δ ⟶ Γ) : (A.pull f).Value :=
  ⟨f ≫ a.val,(Category.assoc _ _ _).trans (congrArg (f ≫ ·) a.2)⟩

theorem term_substitute (a : A.Value) (f : Δ ⟶ Γ) :
    term (substitute a f) = model.reindex (term a) f := rfl

def sections (A : Family Γ) : A.Value ≃ model.Section A :=
  (values A).trans ⟨model.graph,model.read,model.read_graph,model.graph_read⟩

end RSTT.Triangulated.Context
