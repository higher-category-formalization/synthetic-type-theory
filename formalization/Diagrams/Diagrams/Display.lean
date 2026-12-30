import Simplicial

/-!
# Split families of bisimplicial sets

A parameter is a display p : E → P. A type in context W is specified by
its name a : W → P. Its terms are lifts of a. Allowing arbitrary displays
makes this a presheaf construction. Fibrancy is an additional condition.
-/
namespace RSTT.Simplicial.Families
open Transfer Transfer.Double

universe u v w r s t
variable {W : Double.{w}} {V : Double.{v}} {U : Double.{u}}
  {P : Double.{r}} {E : Double.{s}} {X : Double.{t}}

def pair (f : Hom W P) (g : Hom W E) : Hom W (prod P E) where
  app x := (f.app x, g.app x)
  nat a b z := Prod.ext (f.nat a b z) (g.nat a b z)

def fst (W P : Double) : Hom (prod W P) W := ⟨fun z => z.1, fun _ _ _ => rfl⟩
def snd (W P : Double) : Hom (prod W P) P := ⟨fun z => z.2, fun _ _ _ => rfl⟩

/-- Add a parameter on the right without reordering any other inputs. -/
def over (g : Hom V W) (P : Double) : Hom (prod V P) (prod W P) := tensor g (.id _)

/-- Restrict the parameter, keeping the context. -/
def base (W : Double) (i : Hom U V) : Hom (prod W U) (prod W V) := tensor (.id _) i

def one : Double where
  level _ _ := Unit
  pull _ _ _ := ()
  id _ := rfl
  comp _ _ _ _ _ := rfl

def unique (W : Double) : Hom W one := ⟨fun _ => (), fun _ _ _ => rfl⟩

theorem terminal (f g : Hom W one) : f = g := Hom.ext fun _ => rfl

/-- A term in a family with arbitrary display. -/
structure Sec (p : Hom E P) (a : Hom W P) where
  map : Hom W E
  lies : p.comp map = a

namespace Sec

variable {p : Hom E P} {a : Hom W P}

@[ext] theorem ext {f g : Sec p a} (h : f.map = g.map) : f = g := by
  cases f; cases g; cases h; rfl

def pull (s : Sec p a) (g : Hom V W) : Sec p (a.comp g) :=
  ⟨s.map.comp g, congrArg (fun k => Hom.comp k g) s.lies⟩

theorem pull_id (s : Sec p a) : s.pull (.id W) = s := rfl

theorem pull_comp (s : Sec p a) (g : Hom V W) (h : Hom U V) :
    (s.pull g).pull h = s.pull (g.comp h) := rfl

/-- Pullback of the display in the presheaf category. -/
def context (p : Hom E P) (a : Hom W P) : Double where
  level m n := {z : W.level m n × E.level m n // p.app z.2 = a.app z.1}
  pull i j z := ⟨(W.pull i j z.val.1, E.pull i j z.val.2), by
    rw [p.nat, a.nat, z.property]⟩
  id z := Subtype.ext (Prod.ext (W.id z.val.1) (E.id z.val.2))
  comp i j k l z := Subtype.ext (Prod.ext (W.comp i j k l z.val.1) (E.comp i j k l z.val.2))

def drop (p : Hom E P) (a : Hom W P) : Hom (context p a) W :=
  ⟨fun z => z.val.1, fun _ _ _ => rfl⟩

def var (p : Hom E P) (a : Hom W P) : Sec p (a.comp (drop p a)) :=
  ⟨⟨fun z => z.val.2, fun _ _ _ => rfl⟩, Hom.ext fun z => z.property⟩

def extend (g : Hom V W) (s : Sec p (a.comp g)) : Hom V (context p a) where
  app z := ⟨(g.app z,s.map.app z), Hom.at s.lies z⟩
  nat i j z := Subtype.ext (Prod.ext (g.nat i j z) (s.map.nat i j z))

theorem beta_drop (g : Hom V W) (s : Sec p (a.comp g)) :
    (drop p a).comp (extend g s) = g := rfl

theorem beta_var (g : Hom V W) (s : Sec p (a.comp g)) :
    (var p a).pull (extend g s) = s := rfl

theorem eta (g : Hom V (context p a)) :
    extend ((drop p a).comp g) ((var p a).pull g) = g := rfl

theorem extend_comp (g : Hom V W) (s : Sec p (a.comp g)) (h : Hom U V) :
    (extend g s).comp h = extend (g.comp h) (s.pull h) := rfl

def constant (f : Hom W X) : Sec (unique X) (unique W) :=
  ⟨f, terminal _ _⟩

end Sec

/-- Composition on the target of an exponential. -/
def postAt (X : Double) (p : Hom E P) : Hom (Double.power X E) (Double.power X P) where
  app z := p.comp z
  nat _ _ _ := rfl

theorem curry_pre (g : Hom V W) (f : Hom (prod W U) X) :
    curry (f.comp (over g U)) = (curry f).comp g := by
  apply Hom.ext
  intro m n z
  apply Hom.ext
  intro k l y
  exact congrArg f.app (Prod.ext (g.nat _ _ z) rfl)

theorem uncurry_pre (g : Hom V W) (f : Hom W (Double.power U X)) :
    uncurry (f.comp g) = (uncurry f).comp (over g U) := rfl

theorem curry_post (p : Hom E P) (f : Hom (prod W U) E) :
    curry (p.comp f) = (postAt U p).comp (curry f) := rfl

theorem curry_inj {f g : Hom (prod W U) X} (h : curry f = curry g) : f = g :=
  (uncurry_curry f).symm.trans ((congrArg uncurry h).trans (uncurry_curry g))

end RSTT.Simplicial.Families
