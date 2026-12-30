import TriangulatedModel.ThickDescent

/-! Local descent on representable contexts with arbitrary vertical
parameters. The subobject itself need not be a sieve on a shape. -/

open CategoryTheory Opposite Limits TinyInterval.Derived MonoidalCategory CartesianMonoidalCategory
open MonoidalClosed HomotopicalAlgebra HigherToposTheory
open scoped Simplicial TinyInterval.Derived SSet.modelCategoryQuillen
namespace RSTT.IntervalSite
noncomputable section
universe u
attribute [local instance] kanQuillenModelCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 510000

variable {X W Y T E B : Spaces.{u}}

def CoversChains (m : Y ⟶ X) :=
  ∀ (a : SimplexCategory) (d : SimplexCategoryᵒᵖ),
    Function.Surjective ((m.app (op (chain.obj a))).app d)

theorem covers_of_iso (m : Y ⟶ X) [IsIso (onChains.map m)] : CoversChains m := by
  intro a d
  have : IsIso (((onChains.map m).app (op a)).app d) := inferInstance
  exact ((isIso_iff_bijective _).mp this).surjective

theorem Cover.inj (m : Y ⟶ X) [Mono m] : Cover.Injective m := by
  intro A d
  have : Mono (m.app A) := (NatTrans.mono_iff_mono_app _).mp inferInstance A
  have : Mono ((m.app A).app d) := (NatTrans.mono_iff_mono_app _).mp this d
  exact (mono_iff_injective _).mp this

variable {P : Object} {V : SSet.{u}}

abbrev panel (P : Object) (V : SSet.{u}) := represented.{u} P ⊗ (Functor.const _).obj V

abbrev shapePart (P : Object) (V : SSet.{u}) : panel P V ⟶ represented P :=
  fst _ _

theorem lifts_sorted {m : Y ⟶ X} (h : CoversChains m) (a : panel P V ⟶ X)
    {A : Objectᵒᵖ} {d : SimplexCategoryᵒᵖ} (x : ((panel P V).obj A).obj d)
    (s : Sorted (underlying (shapePart P V) A d x)) :
    ∃ y, (m.app A).app d y = (a.app A).app d x := by
  obtain ⟨n,i,j,e⟩ := factors _ s
  let c := op (chain.obj ⦋n⦌)
  let z : ((panel P V).obj c).obj d := (ULift.up.{u} j,x.2)
  have t : ((panel P V).map i.op).app d z = x :=
    Prod.ext (congrArg ULift.up e) rfl
  obtain ⟨y,u⟩ := h ⦋n⦌ d ((a.app c).app d z)
  refine ⟨(Y.map i.op).app d y,?_⟩
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (m.naturality i.op) d) y).trans
    ((congrArg ((X.map i.op).app d) u).trans
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (a.naturality i.op) d) z).symm.trans
        (congrArg ((a.app A).app d) t)))

theorem panel_descent {m : Y ⟶ X} [Mono m] (h : CoversChains m) (a : panel P V ⟶ X)
    (b : W ⟶ panel P V) {l : T ⟶ Y} {r : T ⟶ W}
    (u : IsPullback r l (b ≫ a) m) (R : Cover.Rule.{u}) : R.holds r := by
  have : Mono r := u.mono_fst_of_mono
  apply Cover.sorted r (Cover.inj _) (b ≫ shapePart P V) R
  intro A d x s
  obtain ⟨y,e⟩ := lifts_sorted h a ((b.app A).app d x) s
  obtain ⟨z,v,_⟩ := Types.exists_of_isPullback ((u.app A).app d) x y e.symm
  exact ⟨z,v⟩

theorem panel_sections {m : Y ⟶ X} [Mono m] (h : CoversChains m) (a : panel P V ⟶ X)
    (b : W ⟶ panel P V) {p : E ⟶ B} (c : Sections.Local p) :
    Sections.Stable p (pullback.fst (b ≫ a) m) :=
  panel_descent h a b (IsPullback.of_hasPullback _ _) (Sections.relative c)

end
end RSTT.IntervalSite
