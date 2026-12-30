import UniverseExtension.Decode
import Diagrams.Split.Dependent

/-! A representing object for maps of decoded displays. It lives in the
universe of codes and accepts probes in any Lean universe. -/
namespace RSTT.Simplicial.UniverseExtension.Maps
open Transfer Transfer.Double Families Families.Universe Split
universe u v w
abbrev U := Decode.Codes.{u}
abbrev family := Tests.family.{u} horns
abbrev pairs := prod U.{u} U.{u}
def left : Hom pairs.{u} U.{u} := fst _ _
def right : Hom pairs.{u} U.{u} := snd _ _
def dom := Sec.drop family.{u} left
def cod := Sec.drop family.{u} (right.comp dom)

def Object := sections dom.{u} cod
def endpoints : Hom Object.{u} pairs.{u} := dependent dom cod
def source : Hom Object.{u} U.{u} := left.comp endpoints
def target : Hom Object.{u} U.{u} := right.comp endpoints

variable {X : Double.{v}} {W : Double.{w}} (h : Hom X pairs.{u})

/-- Iterating a pullback along two maps gives the same display as
pulling back along their composite, via an explicit comparison. -/
def join {A : Double.{v}} {B C D : Double.{u}} (p : Hom D C) (a : Hom B C) (h : Hom A B) :
    Comparison (Sec.drop (Sec.drop p a) h) (Sec.drop p (a.comp h)) where
  source := {
    hom := ⟨fun z => ⟨(z.val.1,z.val.2.val.2),z.val.2.property.trans (congrArg a.app z.property)⟩,
      fun _ _ _ => rfl⟩
    inv := ⟨fun z => ⟨(z.val.1,⟨(h.app z.val.1,z.val.2),z.property⟩),rfl⟩,
      fun i j _ => Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext (h.nat i j _) rfl)))⟩
    left z := Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext z.property.symm rfl)))
    right _ := rfl }
  target := ⟨.id _,.id _,fun _ => rfl,fun _ => rfl⟩
  comm _ := rfl

def input : Double.Equiv (Sec.context dom h) (Sec.context family (left.comp h)) :=
  (join family left h).source

abbrev FunctionOn (a b : Hom X U.{u}) := Sec family (b.comp (Sec.drop family a))

def curryBody (f : FunctionOn (left.comp h) (right.comp h)) : Body cod dom h :=
  ⟨Sec.extend (Sec.var dom h).map
    ⟨f.map.comp (input h).hom,Hom.ext fun z =>
      (Hom.at f.lies ((input h).hom.app z)).trans (congrArg right.app z.property.symm)⟩,rfl⟩

def uncurryBody (s : Body cod dom h) : FunctionOn (left.comp h) (right.comp h) :=
  ⟨(Sec.var family (right.comp dom)).map.comp (s.map.comp (input h).inv),by
    apply Hom.ext
    intro m n x
    let z := (input h).inv.app x
    exact (s.map.app z).property.trans (congrArg (right.comp dom).app (Hom.at s.lies z))⟩

theorem curry_uncurry (s : Body cod dom h) : curryBody h (uncurryBody h s) = s := by
  apply Sec.ext; apply Hom.ext; intro m n x
  apply Subtype.ext; apply Prod.ext
  · exact (Hom.at s.lies x).symm
  · exact congrArg ((Sec.var family (right.comp dom)).map.comp s.map).app ((input h).left x)

def pack {a b : Hom X U.{u}} (f : FunctionOn a b) : Hom X Object.{u} :=
  (transpose (curryBody (pair a b) f)).map

def read (t : Hom X Object.{u}) : FunctionOn (source.comp t) (target.comp t) :=
  uncurryBody (endpoints.comp t) (untranspose ⟨t,rfl⟩)

def total {a b : Hom X U.{u}} (f : FunctionOn a b) :
    Hom (Sec.context family a) (Sec.context family b) :=
  Sec.extend (Sec.drop family a) f

theorem read_pack {a b : Hom X U.{u}} (f : FunctionOn a b) : read (pack f) = f := by
  change uncurryBody (pair a b) (untranspose (transpose (curryBody (pair a b) f))) = f
  rw [beta]
  rfl

theorem pack_read (t : Hom X Object.{u}) : pack (read t) = t := by
  change (transpose (curryBody (endpoints.comp t)
    (uncurryBody _ (untranspose (p := dom) (q := cod) (a := endpoints.comp t) ⟨t,rfl⟩)))).map = t
  rw [curry_uncurry,eta]

theorem read_pull (t : Hom X Object.{u}) (g : Hom W X) :
    read (t.comp g) = (read t).pull (lift family (source.comp t) g) := rfl

/-- Equality of maps into Object reduces to the two endpoint codes
and equality of their actions on the decoded families. -/
theorem ext {s t : Hom X Object.{u}} (a : source.comp s = source.comp t)
    (b : target.comp s = target.comp t)
    (e : ∀ {k l} (x : X.level k l) y h h',
      (read s).map.app ⟨(x,y),h⟩ = (read t).map.app ⟨(x,y),h'⟩) : s = t := by
  have h : ∀ {a b c d : Hom X U.{u}} (f : FunctionOn a b) (g : FunctionOn c d),
      a = c → b = d →
      (∀ {k l} (x : X.level k l) y p q, f.map.app ⟨(x,y),p⟩ = g.map.app ⟨(x,y),q⟩) →
      pack f = pack g := by
    intro a b c d f g u v w
    cases u; cases v
    exact congrArg pack (Sec.ext (Hom.ext fun z => w z.val.1 z.val.2 _ _))
  exact (pack_read s).symm.trans ((h (read s) (read t) a b e).trans (pack_read t))

end RSTT.Simplicial.UniverseExtension.Maps
