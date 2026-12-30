import Foundation.Semantics.Descent.Criterion
import Foundation.Semantics.Descent.Frontier

/-!
# A second criterion for derivation independence

The only extra comparisons beyond local head operations concern beta
redexes and the two operations of Figure 3 on elimination spines.
-/
namespace RSTT.Descent
open Ordinary Semantics Classifying
universe o h t s
variable {S : Signature} {T : Language S} {M : CwF.{o,h,t,s}}
  {n m : Nat} {B : Base T n} {Γ : Ctx S n m} {A C P : Ty S n m}
  {a b c : Tm S n m}

namespace Coordinates
variable {D : Coordinates T M}

def OnSpines (D : Coordinates T M) (k : Obstacle) : Prop :=
  ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {a A C},
    Spine B k a → ∀ (x : HasType B Γ a A) (y : HasType B Γ a C), D.Aligned x y

structure Residual (D : Coordinates T M) : Prop where
  compute : D.OnSpines .compute
  split : D.OnSpines .split
  empty : ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {a A},
    Holds B .bot → ∀ (x y : HasType B Γ a A) (w : WFContext B Γ),
    D.val (sectionAt w x) = D.val (sectionAt w y)

namespace Residual
variable (R : D.Residual)
include R

theorem align {k : Obstacle} (r : Spine B k a) (x : HasType B Γ a A) (y : HasType B Γ a C) :
    D.Aligned x y := by
  cases k with
  | compute => exact R.compute r x y
  | split => exact R.split r x y
  | empty =>
    obtain ⟨b⟩ := r.empty
    exact fun _ _ _ _ => R.empty b _ _ _

theorem ambiguity : D.Ambiguity where
  app u x v y _ h := by
    obtain ⟨_,s⟩ := Status.app u v h _
    exact R.align s (.app u x) (.app v y)
  fst u v _ h := by
    obtain ⟨_,s,_⟩ := Status.projections u v h
    exact R.align s _ _
  snd u v _ h := by
    obtain ⟨_,_,s⟩ := Status.projections u v h
    exact R.align s _ _
  eval u t h r v t' h' r' _ i := by
    obtain ⟨_,s⟩ := Status.evaluation u v i _
    exact R.align s (.evalAt u t h r) (.evalAt v t' h' r')

end Residual

theorem spineCriterion : D.TreeIndependent ↔ D.Heads ∧ D.Residual ∧ D.Formations := by
  constructor
  · intro i
    exact ⟨i.heads, ⟨fun _ _ _ => i.aligned, fun _ _ _ => i.aligned,
      fun _ _ _ _ => i.tmRaw rfl rfl⟩, i.formations⟩
  · rintro ⟨h,r,f⟩
    exact criterion.mpr ⟨h,r.ambiguity,f⟩

end Coordinates
end RSTT.Descent
