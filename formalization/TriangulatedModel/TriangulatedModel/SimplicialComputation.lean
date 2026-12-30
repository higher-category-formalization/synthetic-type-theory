import TriangulatedModel.SimplicialTerms

/-!
# A solution of the dependent elimination problem

The branch ranges over an arbitrary map inverted by restriction
to simplices. Its computation path is a term of the split identity
type. A later universal instance makes the choice stable.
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


namespace Context

namespace Family
open Identity
open MonoidalCategory MonoidalClosed

variable {Γ Δ : Cubes.{u}} (A : Family Γ)

theorem from_vertical (a b : A.Value) (e : a.val ≫ A.d.p = b.val ≫ A.d.p)
    (g : Γ ⟶ space A.d.p a.val b.val e) (w : g ≫ over A.d.p a.val b.val e = 𝟙 _) :
    Nonempty (A.identity a b).Value := by
  let k := (A.identity a b).name
  have kl : k ≫ left A.d.p = a.val := pullback.lift_fst _ _ _
  have kr : k ≫ right A.d.p = b.val := pullback.lift_snd _ _ _
  have eq : k ≫ Identity.pair A.d.p = data A.d.p a.val b.val e := by
    apply (boundary A.d.p).isPullback.hom_ext
    · rw [Category.assoc]
      change k ≫ Identity.pair A.d.p ≫ pullback.fst _ _ = _ ≫ pullback.fst _ _
      unfold Identity.pair data
      rw [pullback.lift_fst,pullback.lift_fst]
      apply endpoints_ext
      intro z
      rw [Category.assoc,endpoints_pre,endpoints_pre,← Category.assoc]
      cases z
      · simp only [Bool.false_eq_true,↓reduceIte,kl]
      · simp only [↓reduceIte,kr]
    · rw [Category.assoc]
      change k ≫ Identity.pair A.d.p ≫ pullback.snd _ _ = _ ≫ pullback.snd _ _
      unfold Identity.pair data
      rw [pullback.lift_snd,pullback.lift_snd,← Category.assoc,← Category.assoc,kl]
  have u : Identity.value A.d.p a.val b.val e ≫ (boundary A.d.p).π =
      over A.d.p a.val b.val e ≫ data A.d.p a.val b.val e := pullback.condition
  have t : (g ≫ Identity.value A.d.p a.val b.val e) ≫ (boundary A.d.p).π = k ≫ Identity.pair A.d.p := by
    rw [Category.assoc,u,← Category.assoc,w,Category.id_comp,eq]
  exact ⟨pullback.lift _ _ t,pullback.lift_snd _ _ _⟩

theorem elimination_problem (i : Δ ⟶ Γ) [WeakEquivalence (restrict.map i)]
    (h : A.isSimp.Value) (a : (A.pull i).Value) :
    ∃ g : A.Value, Nonempty ((A.pull i).identity (substitute g i) a).Value := by
  let F := Reflect.replacement i
  let b := A.pair i a
  have := Reflect.strict_lift i A.projection (A.isSimp_iff.mp ⟨h⟩)
  have sq : CommSq b F.i A.projection F.p := ⟨(A.pair_projection i a).trans F.fac.symm⟩
  let u := sq.lift ≫ A.coord
  have e : u ≫ A.d.p = F.p ≫ A.name := by
    unfold u
    rw [Category.assoc,A.square.w,← Category.assoc,sq.fac_right]
  let g : A.Value := ⟨Reflect.split i ≫ u,by
    rw [Category.assoc,e,← Category.assoc,Reflect.split_eq,Category.id_comp]⟩
  have c := (substitute g i).2.trans a.2.symm
  obtain ⟨d,t⟩ := Reflect.image_path A.d.p F.p (Reflect.comparison_trivial i)
    (i ≫ Reflect.split i) F.i
    (by rw [Category.assoc,Reflect.split_eq,Category.comp_id,F.fac]) u A.name e
    (substitute g i).val a.val (Category.assoc _ _ _)
    (by unfold u; rw [← Category.assoc,sq.fac_left];exact A.pair_coord i a) c
  exact ⟨g,(A.pull i).from_vertical _ _ c d t⟩

end Family
end Context
end RSTT.Triangulated
