import TriangulatedModel.CrispDetection

/-!
# Relative tests at an ordinary parameter of a flat family

For a general cubical context mapping to the constant base, tests on
each row can be moved along any map of parameter spaces over K. In
particular each row may use any other row as a parameter, since all
shapes have vertices. No projection to connected components is used.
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

variable {Γ : Cubes.{u}} {A B : Fam K} (f : A ⟶ B) (x : Γ ⟶ constant.obj K)
    {L : SSet.{u}} (α : L ⟶ K) (Q : Shape)

abbrev over (α : L ⟶ K) : Over K ⥤ SSet.{u} := Over.pullback α ⋙ Over.forget _
abbrev row := (over α).map ((evaluate Q).map f)

theorem row_eq :
    WeakEquivalence (((act f).app (Over.mk x)).left.app (op Q)) ↔
      WeakEquivalence (row f (x.app (op Q)) Q) := by
  let a := (IsPullback.of_hasPullback x A.hom).flip.app (op Q)
  let b := (IsPullback.of_hasPullback x B.hom).flip.app (op Q)
  let g := ((act f).app (Over.mk x)).left.app (op Q)
  have w : a.isoPullback.hom ≫ row f (x.app (op Q)) Q = g ≫ b.isoPullback.hom := by
    apply pullback.hom_ext (f := B.hom.app (op Q)) (g := x.app (op Q))
    · have h : row f (x.app (op Q)) Q ≫ pullback.fst (B.hom.app (op Q)) (x.app (op Q)) =
          pullback.fst (A.hom.app (op Q)) (x.app (op Q)) ≫ f.left.app (op Q) := pullback.lift_fst _ _ _
      rw [Category.assoc,h,← Category.assoc,a.isoPullback_hom_fst,Category.assoc,
        b.isoPullback_hom_fst]
      exact (NatTrans.congr_app (act_second f (Over.mk x)) (op Q)).symm
    · have h : row f (x.app (op Q)) Q ≫ pullback.snd (B.hom.app (op Q)) (x.app (op Q)) =
          pullback.snd (A.hom.app (op Q)) (x.app (op Q)) := pullback.lift_snd _ _ _
      rw [Category.assoc,h,a.isoPullback_hom_snd,Category.assoc,b.isoPullback_hom_snd]
      exact (NatTrans.congr_app (act_first f (Over.mk x)) (op Q)).symm
  rw [← weakEquivalence_precomp_iff a.isoPullback.hom,w,weakEquivalence_postcomp_iff]

theorem over_weak {U V : Over K} (u : U ⟶ V) [Fibration U.hom] [Fibration V.hom]
    [WeakEquivalence u.left] : WeakEquivalence ((over α).map u) :=
  weak_after_base_change (IsPullback.of_hasPullback U.hom α)
    (IsPullback.of_hasPullback V.hom α) (Over.w u)
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

theorem over_fib (U : Over K) [Fibration U.hom] :
    Fibration ((Over.pullback α).obj U).hom :=
  (fibration_iff _).mpr ((fibrations _).of_isPullback (IsPullback.of_hasPullback U.hom α)
    (mem_fibrations _))

theorem over_move {U V : Over K} (u : U ⟶ V) [Fibration U.hom] [Fibration V.hom]
    (h : WeakEquivalence ((over α).map u)) {M : SSet.{u}} {β : M ⟶ K}
    (g : M ⟶ L) (e : g ≫ α = β) : WeakEquivalence ((over β).map u) := by
  subst β
  let i := Functor.isoWhiskerRight (Over.pullbackComp g α) (Over.forget _)
  have w := i.hom.naturality u
  have := over_fib α U
  have := over_fib α V
  have : WeakEquivalence (((Over.pullback α).map u).left) := h
  have t := over_weak g ((Over.pullback α).map u)
  rw [← weakEquivalence_postcomp_iff _ (i.hom.app V)]
  refine Eq.mpr (congrArg (fun v => WeakEquivalence v) w) ?_
  rw [weakEquivalence_precomp_iff]
  exact t

def At := ∃ w : Γ ⟶ Fibers.isEquiv f, w ≫ Fibers.proof f = x

variable [Fibration A.hom] [Fibration B.hom]

theorem at_iff :
    At f x ↔ ∀ q : Shape, WeakEquivalence (row f (x.app (op q)) q) := by
  rw [At,Fibers.detects,weak_iff]
  exact ⟨fun h q => (row_eq _ _ _).mp (h _),fun h j => (row_eq _ _ _).mpr (h j.unop)⟩

theorem at_row (h : At f x) (W : Shape) :
    WeakEquivalence (row f (x.app (op W)) Q) := by
  have a : Fibration ((evaluate Q).obj A).hom := Rows.component A.hom inferInstance _
  have b : Fibration ((evaluate Q).obj B).hom := Rows.component B.hom inferInstance _
  let k : Q ⟶ W := OrderHom.const _ (Interval.origin W)
  exact over_move _ ((evaluate Q).map f) ((at_iff f x).mp h Q)
    (Γ.map k.op) ((x.naturality k.op).trans (Category.comp_id _))

end Crisp.Tests
end RSTT.Triangulated
