import Foundation.Semantics.Descent.Formations

/-!
# Exact scope of the local coherence conditions

None of the conditions on observations of different trees introduces
a stronger global assumption than independence at the same judgment.
-/
namespace RSTT.Descent
open Ordinary Semantics Classifying
universe o h t s
variable {S : Signature} {T : Language S} {M : CwF.{o,h,t,s}}
  {n m : Nat} {B : Base T n} {Γ : Ctx S n m} {A C P : Ty S n m}
  {a b c : Tm S n m}

namespace Coordinates
variable {D : Coordinates T M}


structure TreeIndependent (D : Coordinates T M) : Prop where
  tyRaw : ∀ {X} {A C : Code X}, A.expr = C.expr → D.ty A = D.ty C
  tmRaw : ∀ {X} {x y : Value X}, x.expr = y.expr → x.tp = y.tp → D.val x = D.val y

namespace TreeIndependent
variable (I : D.TreeIndependent)
include I

theorem aligned {x : HasType B Γ a A} {y : HasType B Γ a C} : D.Aligned x y :=
  fun _ _ _ _ => I.tmRaw rfl rfl

theorem casts : D.Casts := ⟨fun _ _ => I.tmRaw rfl rfl, fun _ _ _ _ => I.tmRaw rfl rfl⟩

theorem heads : D.Heads := by
  constructor
  · exact I.casts
  all_goals intros; exact I.aligned

theorem ambiguity : D.Ambiguity := by
  constructor <;> intros <;> exact I.aligned

theorem formations : D.Formations := by
  constructor <;> intros <;> exact fun _ => I.tyRaw rfl

end TreeIndependent

theorem criterion : D.TreeIndependent ↔ D.Heads ∧ D.Ambiguity ∧ D.Formations := by
  constructor
  · exact fun i => ⟨i.heads, i.ambiguity, i.formations⟩
  · rintro ⟨h,k,f⟩
    exact ⟨h.tyRaw k f, h.tmRaw k⟩

theorem Basic.independent (L : D.Basic) : D.TreeIndependent := ⟨L.tyRaw, L.tmRaw⟩

theorem Local.independent (L : D.Local) (H : D.Heads) (F : D.Formations) : D.TreeIndependent := by
  apply criterion.mpr
  refine ⟨H,?_,F⟩
  constructor <;> intros <;> exact L.compare H _ _ (by assumption)

end Coordinates
end RSTT.Descent
