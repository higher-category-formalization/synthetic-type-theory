import ReedyModel.LocalUniverses

/-!
# Tagged split families

A tag records the constructors before they are interpreted as geometric
displays. A leaf carries its external display unchanged. Its slot allows
two declarations to use the same display while remaining distinguishable.
All terms are ordinary sections of the original display.
-/
namespace RSTT.Simplicial.Split.Tagged
open Transfer Transfer.Double Families Transfer.Reedy
universe u
noncomputable section

inductive Tag where
  | unit
  | leaf (slot : Nat) (d : Display admissible.{u})
  | pi (A P : Tag)
  | sigma (A P : Tag)
  | identity (A : Tag)
  | ext {I : Cube sig} (φ ψ : Shape I) (P : Tag) (h : Nonempty (Shape.Inclusion theory φ ψ))

def Tag.display : Tag.{u} → Display admissible.{u}
  | .unit => (TypeOver.unit terminal.{u}).d
  | .leaf _ d => d
  | .pi a b => ⟨_,_,function a.display.p b.display.p,function_fib a.display.ok b.display.ok⟩
  | .sigma a b => ⟨_,_,sum a.display.p b.display.p,sum_fib a.display.ok b.display.ok⟩
  | .identity a => ⟨_,_,(paths a.display).q,(paths_valid a.display).endpoints⟩
  | .ext _ _ b h => ⟨_,_,Extension.display (horizontal (inclusion h.some)) b.display.p,
      shape_fibration h.some _ b.display.ok⟩

structure Ty (X : Double.{u}) where
  tag : Tag.{u}
  name : Hom X tag.display.V

structure Elem (X : Double.{u}) where
  tag : Tag.{u}
  point : Hom X tag.display.E

variable {X W Z : Double.{u}}

abbrev Ty.d (T : Ty X) := T.tag.display
abbrev Elem.d (a : Elem X) := a.tag.display

def Ty.forget (T : Ty X) : TypeOver X := ⟨T.d,T.name⟩
def Elem.forget (a : Elem X) : Element admissible X := ⟨a.d,a.point⟩

abbrev Ty.Value (T : Ty X) := T.forget.Value
abbrev Ty.total (T : Ty X) := T.forget.total
abbrev Ty.projection (T : Ty X) := T.forget.projection

def Ty.pull (T : Ty X) (g : Hom W X) : Ty W := ⟨T.tag,T.name.comp g⟩
def Elem.pull (a : Elem X) (g : Hom W X) : Elem W := ⟨a.tag,a.point.comp g⟩
def Elem.type (a : Elem X) : Ty X := ⟨a.tag,a.d.p.comp a.point⟩
def Ty.newest (T : Ty X) : Elem T.total := ⟨T.tag,(Sec.var T.d.p T.name).map⟩

@[simp] theorem Ty.forget_pull (T : Ty X) (g : Hom W X) :
    (T.pull g).forget = T.forget.pull g := rfl

@[simp] theorem Elem.forget_pull (a : Elem X) (g : Hom W X) :
    (a.pull g).forget = a.forget.pull g := rfl

@[simp] theorem Elem.forget_type (a : Elem X) : a.type.forget = a.forget.type := rfl

@[simp] theorem Elem.type_pull (a : Elem X) (g : Hom W X) :
    (a.pull g).type = a.type.pull g := rfl

@[simp] theorem Ty.forget_newest (T : Ty X) : T.newest.forget = T.forget.newest := rfl

theorem Ty.newest_type (T : Ty X) : T.newest.type = T.pull T.projection :=
  congrArg (Ty.mk T.tag) (Sec.var T.d.p T.name).lies

def Elem.asValue (a : Elem X) {T : Ty X} (e : a.type = T) : T.Value := by
  subst T
  exact ⟨a.point,rfl⟩

theorem Elem.recover (a : Elem X) {T : Ty X} (e : a.type = T) :
    (⟨T.tag,(a.asValue e).map⟩ : Elem X) = a := by
  subst T
  rfl

theorem Ty.asValue_newest (T : Ty X) :
    T.newest.asValue T.newest_type = Sec.var T.d.p T.name :=
  Sec.ext (eq_of_heq (Elem.mk.inj (T.newest.recover T.newest_type)).2)

def Ty.elem (T : Ty X) (s : T.Value) : Elem X := ⟨T.tag,s.map⟩

theorem Ty.elem_type (T : Ty X) (s : T.Value) : (T.elem s).type = T :=
  congrArg (Ty.mk T.tag) s.lies

theorem Ty.elem_pull (T : Ty X) (s : T.Value) (g : Hom W X) :
    (T.elem s).pull g = (T.pull g).elem (s.pull g) := rfl

theorem Ty.elem_inj {T : Ty X} {s t : T.Value} (e : T.elem s = T.elem t) : s = t :=
  Sec.ext (eq_of_heq (Elem.mk.inj e).2)

theorem Ty.unique (T : Ty X) {f g : Hom W T.total}
    (s : T.projection.comp f = T.projection.comp g) (t : T.newest.pull f = T.newest.pull g) :
    f = g := T.forget.unique s (congrArg Elem.forget t)

theorem Ty.ext {A B : Ty X} (k : A.tag = B.tag) (e : A.forget = B.forget) : A = B := by
  cases A with
  | mk a x =>
    cases B with
    | mk b y =>
      cases k
      exact congrArg (Ty.mk a) (eq_of_heq (Family.mk.inj e).2)

theorem Elem.ext {a b : Elem X} (k : a.tag = b.tag) (e : a.forget = b.forget) : a = b := by
  cases a with
  | mk i x =>
    cases b with
    | mk j y =>
      cases k
      exact congrArg (Elem.mk i) (eq_of_heq (Element.mk.inj e).2)

end
end RSTT.Simplicial.Split.Tagged
