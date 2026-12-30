import NerveYoneda.Yoneda

/-!
# Initial objects and representability

RS 9.6–9.10 for ordinary categories. A chosen initial object contracts
the nerve. In the category of elements, uniqueness of the arrow out of
an initial object identifies it with an inverse to the Yoneda map.
-/
namespace RSTT.Simplicial.Transfer.NerveYoneda
open Double Geometric Geometric.Nerves
universe u v r s w t

open Families Family

namespace Yoneda
variable {C : Cat.{u,v}} {F : Family.{u,v,w} C} {x : C.Obj}

structure Initial (x : C.Obj) where
  arrow : ∀ y, Between C x y
  unique : ∀ y (f : Between C x y), f = arrow y

namespace Initial
variable (I : Initial x)

def sectionMap : Sec (represent x).π (Hom.id C.object) where
  map := {
    app z := ⟨z,I.arrow (z.obj 0)⟩
    nat a _ z := congrArg (fun g => Sigma.mk (z.pull a) g)
      (I.unique _ ((I.arrow _).seq (edge z (Fin.zero_le (a 0))))).symm }
  lies := rfl

theorem origin_eq : I.sectionMap.map.comp (constant Families.one x) = origin x :=
  Hom.ext fun z => congrArg (fun f => Sigma.mk ((constant Families.one x).app z) f)
    (I.unique x (.id x)).symm

def contraction : Contraction (Hom.id C.object) (constant Families.one x) where
  run := (cone x).run.comp (over I.sectionMap.map intervalObject)
  src := congrArg (fun g => Hom.comp g I.sectionMap.map) (cone x).src
  tgt := congrArg (fun g => Hom.comp g I.sectionMap.map) (cone x).tgt
  fixed := (congrArg (fun g => (cone x).run.comp (over g intervalObject)) I.origin_eq).trans
    (cone_fixed x)

variable {E : Double.{r}} {p : Hom E C.object}
  (S : StartLift.{r,max u v,max u v} p) (S₀ : StartLift.{r,max u v,0} p)

include S₀ in
theorem beta (a : Sec p (constant Families.one x)) :
    (I.contraction.extend S a).pull (constant Families.one x) = a :=
  I.contraction.evaluate_extend S S₀ a

theorem eta (s : Sec p (Hom.id C.object)) :
    I.contraction.extend S (s.pull (constant Families.one x)) = s :=
  I.contraction.section_eta S s

end Initial

structure InitialElement (a : F.Element) where
  arrow : ∀ b : F.Element, Maps a b
  unique : ∀ b (g : Maps a b), g = arrow b

def initialIdentity (x : C.Obj) :
    InitialElement (F := represent x) ⟨x,Between.id x⟩ where
  arrow b := ⟨b.2, Between.left b.2⟩
  unique _ g := Maps.ext ((Between.left g.base).symm.trans g.acts)

/-- A pointwise bijective natural transformation. -/
structure Represents (g : NatMap (represent x) F) where
  inv : ∀ y, F.obj y → Between C x y
  left : ∀ y f, inv y (g.app y f) = f
  right : ∀ y b, g.app y (inv y b) = b

namespace Represents
variable {g : NatMap (represent x) F} (R : Represents g)

include R in
theorem injective (y) {f h : Between C x y} (e : g.app y f = g.app y h) : f = h :=
  (R.left y f).symm.trans ((congrArg (R.inv y) e).trans (R.left y h))

def inverseNat : NatMap F (represent x) where
  app := R.inv
  natural f a := R.injective _
    (((g.natural f (R.inv _ a)).symm.trans
      (congrArg (F.map f) (R.right _ a))).trans (R.right _ _).symm)

def initial : InitialElement (F := F) ⟨x,evaluation g⟩ where
  arrow b := ⟨R.inv b.1 b.2, (determination g _).symm.trans (R.right _ _)⟩
  unique b h := Maps.ext (R.injective b.1
    ((determination g h.base).trans (h.acts.trans (R.right _ _).symm)))

end Represents

def InitialElement.represents {a : F.Element} (I : InitialElement a) :
    Represents (inverse (F := F) a.2) where
  inv y b := (I.arrow ⟨y,b⟩).base
  left _ f := congrArg Maps.base (I.unique _ (Maps.lift a f)).symm
  right y b := (I.arrow ⟨y,b⟩).acts

theorem representable_iff (F : Family C) (x : C.Obj) :
    (∃ g : NatMap (represent x) F, Nonempty (Represents g)) ↔
      ∃ a : F.obj x, Nonempty (InitialElement (F := F) ⟨x,a⟩) :=
  ⟨fun ⟨g,⟨r⟩⟩ => ⟨evaluation g, ⟨r.initial⟩⟩,
    fun ⟨a,⟨i⟩⟩ => ⟨inverse (F := F) a, ⟨i.represents⟩⟩⟩

end Yoneda
end RSTT.Simplicial.Transfer.NerveYoneda
