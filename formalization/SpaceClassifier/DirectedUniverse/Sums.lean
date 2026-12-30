import DirectedUniverse.Inclusion

/-!
# Dependent sums of space codes

Closure uses only composition and base change of left fibrations.
The chosen code represents the same ambient sum display with explicit
inverse comparison on terms.
-/
namespace RSTT.Simplicial.DirectedUniverse.Sums
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension
universe u v w
set_option backward.isDefEq.respectTransparency false

theorem compose {E : Double.{u}} {B : Double.{v}} {C : Double.{w}}
    {p : Hom E B} {q : Hom C E} (hp : tests.Pass p) (hq : tests.Pass q) :
    tests.Pass (p.comp q) := by
  intro j a b e
  obtain ⟨y,hy,py⟩ := hp j (q.comp a) b e
  obtain ⟨x,hx,qx⟩ := hq j a y hy.symm
  exact ⟨x,hx,(congrArg p.comp qx).trans py⟩

theorem closed {E B C D : Double.{u}} {p : Hom E B} {q : Hom C D}
    (hp : tests.Pass p) (hq : tests.Pass q) : tests.Pass (sum p q) :=
  compose (tests.pull (pullback p (proj p D)) hp) (tests.pull (pullback q (ev p D)) hq)

def classify : Classification (sum pointed.{u} pointed) pointed :=
  tests.classify (Small.sigma tests.smallFamily tests.smallFamily)
    (closed tests.generic_pass tests.generic_pass)

variable {W X : Double.{u+1}} {a : Hom X Spaces.{u}}
  {b : Hom (Sec.context pointed a) Spaces.{u}}

def sigma (b : Hom (Sec.context pointed a) Spaces.{u}) :=
  classify.name.comp (encode b).map

theorem sigma_pull (b : Hom (Sec.context pointed a) Spaces.{u}) (g : Hom W X) :
    sigma (a := a.comp g) (b.comp (lift pointed a g)) = (sigma b).comp g :=
  congrArg classify.name.comp (name_pull b g)

def tuple (x : Sec pointed a) (y : Sec pointed (b.comp (graph x))) : Sec pointed (sigma b) :=
  classify.encode (Split.tuple x y)

theorem decode_tuple (x : Sec pointed a) (y : Sec pointed (b.comp (graph x))) :
    classify.decode (tuple x y) = Split.tuple x y := classify.beta _

set_option maxHeartbeats 600000 in
theorem tuple_pull (x : Sec pointed a) (y : Sec pointed (b.comp (graph x))) (g : Hom W X) :
    (tuple (b := b.comp (lift pointed a g)) (x.pull g) (y.pull g)).map =
      (tuple x y).map.comp g := congrArg classify.tag.comp (tuple_natural (p := pointed) (q := pointed) (a := a) (b := b) x y g)

end RSTT.Simplicial.DirectedUniverse.Sums
