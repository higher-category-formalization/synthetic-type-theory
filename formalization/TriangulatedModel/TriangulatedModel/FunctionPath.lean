import TriangulatedModel.BasedInduction

/-! # Action of a nondependent function on paths by the split based eliminator -/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] kanQuillenModelCategory


namespace Family
variable {X : Cubes.{u}} (D B : Family X) (f : (B.pull D.projection).Value)

def atArg (x : D.Value) : B.Value :=
  ⟨D.graph x ≫ f.val,by
    have e : f.val ≫ B.d.p = D.projection ≫ B.name := f.2
    change (_ ≫ _) ≫ B.d.p = B.name
    rw [Category.assoc,e,graph_projection_assoc]⟩

variable (x : D.Value)

def moving : (B.pull (D.drop x)).Value :=
  ⟨(D.dependent x).projection ≫ f.val,by
    have e : f.val ≫ B.d.p = D.projection ≫ B.name := f.2
    change (_ ≫ _) ≫ B.d.p = (_ ≫ _) ≫ B.name
    rw [Category.assoc,e,Category.assoc]⟩

abbrev apMotive := (B.pull (D.drop x)).identity
  (substitute (D.atArg B f x) (D.drop x)) (D.moving B f x)

variable (y : D.Value) (p : (D.identity x y).Value)

theorem apMotive_name :
    D.double x y p ≫ (D.apMotive B f x).name =
      (B.identity (D.atArg B f x) (D.atArg B f y)).name := by
  apply pullback.hom_ext (f := B.d.p) (g := B.d.p)
  · change (_ ≫ pullback.lift _ _ _) ≫ _ = pullback.lift _ _ _ ≫ _
    erw [Category.assoc,pullback.lift_fst,pullback.lift_fst]
    change D.double x y p ≫ D.drop x ≫ (D.atArg B f x).val = _
    rw [← Category.assoc,D.double_drop,Category.id_comp]
  · change (_ ≫ pullback.lift _ _ _) ≫ _ = pullback.lift _ _ _ ≫ _
    erw [Category.assoc,pullback.lift_snd,pullback.lift_snd]
    exact D.double_proj_assoc _ _ _ _

def apBranch : ((D.apMotive B f x).pull (D.atRefl x)).Value :=
  ⟨(B.refl (D.atArg B f x)).val,(B.refl (D.atArg B f x)).2.trans
    (D.apMotive_name B f x x (D.refl x)).symm⟩

def ap : (B.identity (D.atArg B f x) (D.atArg B f y)).Value :=
  let z := D.ind x (D.apMotive B f x) (D.apBranch B f x) y p
  ⟨z.val,z.2.trans (D.apMotive_name B f x y p)⟩

theorem ap_refl : D.ap B f x x (D.refl x) = B.refl (D.atArg B f x) := by
  apply Subtype.ext
  have h := congrArg Subtype.val (D.ind_beta x (D.apMotive B f x) (D.apBranch B f x))
  exact h

end Family
end RSTT.Triangulated.Context
