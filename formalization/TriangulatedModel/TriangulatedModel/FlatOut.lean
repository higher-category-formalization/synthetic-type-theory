import TriangulatedModel.FlatPathChange

/-!
# Extracting from the small flat box

Extend the counit of the flat modality once over the replacement
of the local display. Reading at a name gives a term over the
ordinary context. The key of the flat-to-plain cell identifies
its family.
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



open RSTT.LICS
namespace Context.Locked
open ModeAction Modal.Paths


open Mode
abbrev accessFlat := bottom plain

variable (D : Display.{u+1}) (h : D.Bounded)

abbrev flatDisplay := boundedFactor .flat D h
abbrev counitAt (X : Cubes.{u+1}) : (read flat).obj X ⟶ X :=
  (ModeAction.change accessFlat).app X

theorem expose :
    ∃ p : (flatDisplay D h).q.left ⟶ D.E,
      (flatDisplay D h).i.left ≫ p = counitAt D.E ∧
      p ≫ D.p = (flatDisplay D h).q.hom ≫ counitAt D.V := by
  let R := flatDisplay D h
  have : Cofibration R.i.left := (cof_iff _).mpr R.mono
  have s : CommSq (counitAt D.E) R.i.left D.p (R.q.hom ≫ counitAt D.V) := by
    constructor
    rw [← Category.assoc,Over.w]
    exact ((ModeAction.change accessFlat).naturality D.p).symm
  exact ⟨s.lift,s.fac_left,s.fac_right⟩

def extract := (expose D h).choose

variable {Γ Δ : Cubes.{u+1}} (A : Family ((lock .flat).obj Γ)) (s : A.d.Bounded)

abbrev unlocked := A.pull ((key accessFlat).app Γ)

theorem unlock_name :
    (unlocked A).name = name flat A ≫ counitAt A.d.V :=
  ModeAction.transpose (Γ := Γ) accessFlat A.name

def out (x : (smallBox flat A s).Value) : (unlocked A).Value :=
  ⟨x.val ≫ extract A.d s,by
    change (_ ≫ _) ≫ A.d.p = (unlocked A).name
    rw [Category.assoc,extract,(expose _ _).choose_spec.2,← Category.assoc]
    exact (congrArg (· ≫ _) x.2).trans (unlock_name A).symm⟩

theorem out_beta (x : A.Value) :
    out A s (introSmall A s x) = substitute x ((key accessFlat).app Γ) := by
  apply Subtype.ext
  change ((adj flat).homEquiv _ _ x.val ≫ (flatDisplay A.d s).i.left) ≫
    extract A.d s = (key accessFlat).app Γ ≫ x.val
  rw [Category.assoc,extract,(expose _ _).choose_spec.1]
  exact (ModeAction.transpose (Γ := Γ) accessFlat x.val).symm

theorem out_change (k : Δ ⟶ Γ) (x : (smallBox flat A s).Value)
    (y : (smallBox flat (subst flat A k) s).Value) (e : y.val = k ≫ x.val) :
    (out _ _ y).val = k ≫ (out _ _ x).val := by
  change y.val ≫ extract A.d s = k ≫ x.val ≫ extract A.d s
  rw [e,Category.assoc]

end Context.Locked
end RSTT.Triangulated
