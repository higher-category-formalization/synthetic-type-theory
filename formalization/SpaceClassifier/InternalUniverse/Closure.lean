import InternalUniverse.SmallExtension

/-!
# Coding extension types by generic names

One classification of the entire Leibniz exponential produces codes
and term operations over every parameter. No further choices are made
when the ambient context changes.
-/

namespace RSTT.Simplicial.Families.Universe
open Transfer Transfer.Double Extension
universe u v w r s t h c d
variable {E : Double.{v}} {P : Double.{w}} {p : Hom E P}
  {D : Double.{d}} {C : Double.{c}} {q : Hom D C}
  {K : Double.{r}} {L : Double.{s}} {i : Hom K L}
  {W : Double.{t}} {V : Double.{h}}

/-- Fixed arity, possibly large parameter object. -/
abbrev Closure (i : Hom K L) (p : Hom E P) (q : Hom D C) :=
  Classification (display i p) q

def formation (i : Hom K L) : Closure i generic.{u} generic.{max u s} :=
  (small.extension i).classification

/-- Small section domains preserve the level, independently of boundary size. -/
def closed {L : Double.{0}} (i : Hom K L) : Closure i generic.{u} generic.{u} :=
  formation i

namespace Closure
variable (F : Closure i p q) {a : Hom (prod W L) P} {b : Sec p (a.comp (base W i))}

def code (b : Sec p (a.comp (base W i))) := F.name.comp (name (i := i) (a := a) b)

theorem code_pull (b : Sec p (a.comp (base W i))) (g : Hom V W) :
    F.code (a := a.comp (over g L)) (b.pull (over g K)) = (F.code (a := a) b).comp g :=
  congrArg F.name.comp (name_pull (a := a) (i := i) b g)

def pack (x : Body b) : Sec q (F.code (a := a) b) := F.encode (abstractBody x)

def openTerm (t : Sec q (F.code (a := a) b)) : Body b :=
  openBody (F.decode (a := name (a := a) (i := i) b) t)

theorem beta (x : Body b) : F.openTerm (F.pack x) = x := by
  unfold openTerm pack
  rw [Classification.beta, Extension.beta]

theorem eta (t : Sec q (F.code (a := a) b)) : F.pack (F.openTerm (a := a) (b := b) t) = t := by
  unfold pack openTerm
  erw [Extension.eta, Classification.eta]

def restrictTerm (t : Sec q (F.code (a := a) b)) (g : Hom V W) :
    Sec q (F.code (a := a.comp (over g L)) (b.pull (over g K))) :=
  ⟨t.map.comp g, (congrArg (fun f => Hom.comp f g) t.lies).trans (F.code_pull b g).symm⟩

theorem pack_pull (x : Body b) (g : Hom V W) :
    F.pack (x.pull g) = F.restrictTerm (a := a) (b := b) (F.pack x) g :=
  Sec.ext (congrArg F.tag.comp (congrArg Sec.map (abstract_pull x g)))

theorem open_pull (t : Sec q (F.code (a := a) b)) (g : Hom V W) :
    F.openTerm (a := a.comp (over g L)) (b := b.pull (over g K))
      (F.restrictTerm (a := a) (b := b) t g) = (F.openTerm (a := a) (b := b) t).pull g := by
  have e := F.pack_pull (F.openTerm (a := a) (b := b) t) g
  rw [F.eta] at e
  erw [← e, F.beta]

def eval (t : Sec q (F.code (a := a) b)) (z : Hom W L) :
    Sec p (a.comp (pair (.id _) z)) :=
  (F.openTerm (a := a) (b := b) t).sectionOn.pull (pair (.id _) z)

theorem eval_beta (x : Body b) (z : Hom W L) :
    F.eval (a := a) (b := b) (F.pack x) z = x.sectionOn.pull (pair (.id _) z) := by
  rw [eval, F.beta]

theorem eval_boundary (t : Sec q (F.code (a := a) b)) (z : Hom W K) :
    F.eval (a := a) (b := b) t (i.comp z) = b.pull (pair (.id _) z) :=
  congrArg (fun s => Sec.pull s (pair (.id _) z)) (F.openTerm (a := a) (b := b) t).boundary

theorem eval_pull (t : Sec q (F.code (a := a) b)) (g : Hom V W) (z : Hom W L) :
    F.eval (a := a.comp (over g L)) (b := b.pull (over g K))
      (F.restrictTerm (a := a) (b := b) t g) (z.comp g) =
    (F.eval (a := a) (b := b) t z).pull g := by
  unfold eval
  rw [F.open_pull]
  rfl

end Closure
end RSTT.Simplicial.Families.Universe
