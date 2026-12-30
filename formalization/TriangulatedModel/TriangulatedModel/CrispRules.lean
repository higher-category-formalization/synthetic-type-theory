import TriangulatedModel.CrispLines

/-!
# Three rules as maps of proof families

A countable product in the slice represents the simultaneous tests
for all natural numbers. The maps below are fixed on the generic
parameters, so ordinary substitution simply precomposes them.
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

namespace Crisp.Tests
open Universe.Split
variable {K : SSet.{u}}

variable {A B : Fam K} (f : A ⟶ B)

abbrev predicate (f : A ⟶ B) : Fam K := Over.mk (Fibers.proof f)
abbrev all (Z : ℕ → Fam K) : Fam K := ∏ᶜ Z

theorem all_fib (Z : ℕ → Fam K) (h : ∀ n, Fibration (Z n).hom) :
    Fibration (all Z).hom := by
  rw [fibration_iff,← trivialCofibrations_rlp]
  intro X Y i hi
  constructor
  intro a b sq
  let j : Over.mk (a ≫ (all Z).hom) ⟶ Over.mk b := Over.homMk i sq.w.symm
  let u : Over.mk (a ≫ (all Z).hom) ⟶ all Z := Over.homMk a rfl
  have e (n : ℕ) : ∃ g : Over.mk b ⟶ Z n, j ≫ g = u ≫ Pi.π Z n := by
    have := h n
    have := MorphismProperty.hasLiftingProperty_of_wfs _ _ hi (mem_fibrations (Z n).hom)
    have s : CommSq (u ≫ Pi.π Z n).left i (Z n).hom b := ⟨(Over.w _).trans sq.w⟩
    exact ⟨Over.homMk s.lift s.fac_right,Over.OverMorphism.ext s.fac_left⟩
  let g : Over.mk b ⟶ all Z := Pi.lift fun n => (e n).choose
  have w : j ≫ g = u := by
    apply Pi.hom_ext
    intro n
    rw [Category.assoc]
    exact (congrArg (j ≫ ·) (Pi.lift_comp_π (fun j => (e j).choose) n)).trans (e n).choose_spec
  exact CommSq.HasLift.mk' ⟨g.left,congrArg (fun t => Over.Hom.left t) w,Over.w g⟩

variable (A)

def output (S : Replacement (raw A)) [Fibration A.hom] : S.q ⟶ A :=
  (extend_counit A S).choose

def rule5 (S : Replacement (raw A)) [Fibration A.hom] :
    predicate (line A) ⟶ predicate (output A S) :=
  let h : At (line A) (Fibers.proof (line A)) := ⟨𝟙 _,Category.id_comp _⟩
  let e := relative5 A _ S (extend_counit A S).choose_spec h
  Over.homMk e.choose e.choose_spec

variable {A}
variable (p : ∀ n, Box (Shape.cube n) A) (q : ∀ n, Box (Shape.cube n) B)

abbrev cubes (n : ℕ) := predicate (push (post (Shape.cube n) f) (p n) (q n))

theorem tests_fib : Fibration (all (cubes f p q)).hom :=
  all_fib _ (fun _ => Fibers.proof_fibration _)

def rule6 [Fibration A.hom] [Fibration B.hom] :
    all (cubes f p q) ⟶ predicate f :=
  let h : At f (all (cubes f p q)).hom := (relative6 _ _ p q).mpr fun n =>
    ⟨(Pi.π (cubes f p q) n).left,Over.w _⟩
  Over.homMk h.choose h.choose_spec

variable (A) (s : ∀ n, Box (Shape.chain ⦋n⦌) A)
    (t : ∀ n, Box (Shape.chain ⦋n⦌) (reflect A))

abbrev simplices (n : ℕ) := predicate (push (post (Shape.chain ⦋n⦌) (unit A)) (s n) (t n))

def rule7 : Over.mk (𝟙 (constant.obj K)) ⟶ all (simplices A s t) :=
  Pi.lift (fun n => Over.homMk (axiom7 A n (s n) (t n)).choose
    (axiom7 A n (s n) (t n)).choose_spec)

theorem simplex_fib : Fibration (all (simplices A s t)).hom :=
  all_fib _ (fun _ => Fibers.proof_fibration _)

end Crisp.Tests
end RSTT.Triangulated
