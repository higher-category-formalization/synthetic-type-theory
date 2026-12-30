import TriangulatedModel.ClassifySpans

/-!
# The pushout package at the generic span

A single small code fixes the underlying family. Its injections
and its path are kept fixed as the motive varies. The witness for
the actual restriction abstracts over all small motives. Evaluation
on the generic motive recovers the original witness.
-/
open CategoryTheory Opposite Limits
open TinyInterval.Derived
open scoped Simplicial

noncomputable section
namespace RSTT.Triangulated

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

open HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
attribute [local instance] kanQuillenModelCategory


namespace HomotopyPushout
open Universe Universe.Split
variable {B : Cubes.{u+1}} {A X Y Z : Over B}

open Branches Transport

namespace Rule

variable (f : A ⟶ X) (g : A ⟶ Y) (Q : Replacement (rawSum f g))

abbrev gluing := Products.display A.hom
  (Identity.over Q.q.hom (src f g Q) (tgt f g Q) (path_over f g Q))

def glueAt : Term (Identity.over Q.q.hom (src f g Q) (tgt f g Q) (path_over f g Q)) :=
  ⟨gluePath f g Q,gluePath_base f g Q⟩

def gluingTerm : Term (gluing f g Q) := Term.bind _ _ (glueAt f g Q)

theorem gluing_code (ha : HasCode A.hom) (hq : HasCode Q.q.hom) : HasCode (gluing f g Q) :=
  ha.pi (hq.identity _ _ _)

theorem gluing_compute :
    Products.evaluate A.hom (Identity.over Q.q.hom (src f g Q) (tgt f g Q) (path_over f g Q))
        (𝟙 _) (gluingTerm f g Q).val (gluingTerm f g Q).over ≫
      Identity.value Q.q.hom (src f g Q) (tgt f g Q) (path_over f g Q) =
      pullback.snd (𝟙 _) A.hom ≫ MonoidalClosed.curry (pathMap f g Q) := by
  have e := Term.beta A.hom _ (glueAt f g Q)
  exact (congrArg (· ≫ Identity.value Q.q.hom (src f g Q) (tgt f g Q) (path_over f g Q)) e).trans
    ((Category.assoc _ _ _).trans (congrArg (pullback.snd (𝟙 _) A.hom ≫ ·)
      (gluePath_value f g Q)))

variable [Fibration A.hom] [Fibration X.hom] [Fibration Y.hom]

attribute [local instance] input_fib family_fib

theorem all_trivial : trivialFibrations _ (allMotives f g Q) := by
  rw [← cofibrations_rlp]
  intro K L i hi
  have := (cof_iff i).mp ((cofibration_iff _).mpr hi)
  constructor
  intro a x sq
  apply Products.relift (names f g Q).hom (evidence f g Q) sq
  exact Branches.witnesses (spanL f g Q) (spanR f g Q) (pushed f g Q)
    (family f g Q) (transport f g Q) (operation f g Q) _

structure Package where
  replacement : Replacement (rawSum f g)
  code : B ⟶ U.{u}
  classify : replacement.q.left ⟶ Universe.Total
  decoded : IsPullback classify replacement.q.hom Universe.generic code
  gluingSmall : HasCode (gluing f g replacement)
  witnessSmall : HasCode (evidence f g replacement)
  all : Term (allMotives f g replacement)
  beta : Products.evaluate (names f g replacement).hom (evidence f g replacement) (𝟙 _)
    all.val all.over = pullback.snd (𝟙 _) (names f g replacement).hom ≫ (atMotive f g replacement).val

def package (ha : HasCode A.hom) (hx : HasCode X.hom) (hy : HasCode Y.hom) :
    Package f g := by
  let R := (bounded_sum f g ha hx hy).choose
  have h : HasCode R.q.hom := (bounded_sum f g ha hx hy).choose_spec.1
  exact ⟨R,h.choose,h.choose_spec.choose,h.choose_spec.choose_spec,gluing_code f g R ha h,
    witness_code f g R ha hx hy h,simultaneous f g R,simultaneous_beta f g R⟩

end Rule

namespace Spans

def pushout : Rule.Package f.{u} g :=
  Rule.package _ _ (coded _) (coded _) (coded _)

abbrev code := pushout.{u}.code

def gluing := Rule.gluingTerm f.{u} g pushout.replacement

theorem decoded : IsPullback pushout.{u}.classify pushout.replacement.q.hom
    Universe.generic code := pushout.decoded

theorem at_span {C : Cubes.{u+1}} (x : C ⟶ base.{u}) :
    IsPullback (pullback.snd x pushout.replacement.q.hom ≫ pushout.classify)
      (pullback.fst x pushout.replacement.q.hom) Universe.generic (x ≫ code) :=
  (IsPullback.of_hasPullback _ _).flip.paste_horiz decoded

theorem witnesses : trivialFibrations _ (Rule.allMotives f.{u} g pushout.replacement) :=
  Rule.all_trivial _ _ _

end Spans
end HomotopyPushout
end RSTT.Triangulated
