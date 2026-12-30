import TriangulatedModel.PushoutMotive

/-!
# Simultaneous equivalence for all small motives

Pull the chosen replacement back to the context of the generic
motive. The internal witness there abstracts to a section of the
dependent product over motives.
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

structure Term {E : Cubes.{u+1}} (p : E ⟶ B) where
  val : B ⟶ E
  over : val ≫ p = 𝟙 _

namespace Term
variable {D E : Cubes.{u+1}} (p : E ⟶ B) (q : D ⟶ E) (e : Term q)

def bind : Term (Products.display p q) :=
  ⟨Products.abstraction p q (𝟙 _) (pullback.snd _ _ ≫ e.val) (by
      rw [Category.assoc,e.over,Category.comp_id]),
    Products.abstraction_over _ _ _ _ _⟩

theorem beta :
    Products.evaluate p q (𝟙 _) (bind p q e).val (bind p q e).over =
      pullback.snd (𝟙 _) p ≫ e.val := Products.beta _ _ _ _ _

end Term

variable (f : A ⟶ X) (g : A ⟶ Y) (Q : Replacement (rawSum f g))
    [Fibration A.hom] [Fibration X.hom] [Fibration Y.hom]

abbrev names := Motive.names Q.q
abbrev spanL := Substitution.arrow (names f g Q) f
abbrev spanR := Substitution.arrow (names f g Q) g
abbrev pushed := Substitution.pull (names f g Q) f g Q
abbrev family : Over (pushed f g Q).q.left := Motive.genericMotive Q.q

def transport := @carry _ _ _ (pushed f g Q).q.hom (family f g Q).hom
  (pushed f g Q).fib (Motive.fib Q.q)

def operation := @action _ _ _ (pushed f g Q).q.hom (family f g Q).hom
  (transport f g Q) (pushed f g Q).fib (Motive.fib Q.q)

abbrev arrow := restriction (spanL f g Q) (spanR f g Q) (pushed f g Q) (family f g Q)
  (transport f g Q) (operation f g Q)

abbrev evidence := Fibers.proof (arrow f g Q)

local instance input_fib (T K : Over B) [Fibration T.hom] :
    Fibration (Substitution.arg K T).hom := Substitution.arg_fib _ _

local instance family_fib : Fibration (family f g Q).hom := Motive.fib _

theorem exists_witness : ∃ e, e ≫ evidence f g Q = 𝟙 _ :=
  Branches.equivalence _ _ _ _ _ _

def atMotive : Term (evidence f g Q) :=
  ⟨(exists_witness f g Q).choose,(exists_witness f g Q).choose_spec⟩

abbrev allMotives := Products.display (names f g Q).hom (evidence f g Q)

def simultaneous : Term (allMotives f g Q) :=
  Term.bind _ _ (atMotive f g Q)

theorem simultaneous_beta :
    Products.evaluate (names f g Q).hom (evidence f g Q) (𝟙 _)
      (simultaneous f g Q).val (simultaneous f g Q).over =
      pullback.snd (𝟙 _) (names f g Q).hom ≫ (atMotive f g Q).val :=
  Term.beta _ _ _

theorem witness_code (ha : HasCode A.hom) (hx : HasCode X.hom)
    (hy : HasCode Y.hom) (hq : HasCode Q.q.hom) : HasCode (evidence f g Q) :=
  Codes.witness _ _ _ _ _ _ (Codes.input _ _ ha) (Codes.input _ _ hx)
    (Codes.input _ _ hy) (Codes.input _ _ hq) (Motive.code Q.q)

theorem all_fibrant : Fibration (allMotives f g Q) := by
  have := Motive.names_fib Q.q
  have h : Fibration (Section.allSections (family f g Q)).hom :=
    Products.fibration _ _
  have t := Branches.after_fib (spanL f g Q) (spanR f g Q) (pushed f g Q) (family f g Q)
    (transport f g Q)
  have := Fibers.proof_fibration (arrow f g Q)
  exact Products.fibration _ _

end Rule
end HomotopyPushout
end RSTT.Triangulated
