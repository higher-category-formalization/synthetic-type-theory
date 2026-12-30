import TriangulatedModel.Contractible

/-!
# Relative mapping path factorization

For a function of families the homotopy fiber over b consists of a
and a vertical path from its image to b. The projection is an injective
fibration. After every base change it is trivial exactly when the
function is a weak equivalence.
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

namespace Fibers
open Contracts Universe.Split

variable {B X : Cubes.{u}} {p q : Over B} (f : p ⟶ q)

abbrev graph := pullback f.left (src q.hom)
abbrev arg : graph f ⟶ p.left := pullback.fst _ _
abbrev path : graph f ⟶ Identity.Path q.hom := pullback.snd _ _
abbrev project : graph f ⟶ q.left := path f ≫ tgt q.hom

theorem arg_project : arg f ≫ p.hom = project f ≫ q.hom := by
  have c : arg f ≫ f.left = path f ≫ src q.hom := pullback.condition
  rw [← Over.w f, ← Category.assoc, c, Category.assoc, src_base, project, Category.assoc (path f) (tgt q.hom)]

def enter : p.left ⟶ graph f :=
  pullback.lift (𝟙 _) (f.left ≫ Identity.refl q.hom) (by
    rw [Category.id_comp, Category.assoc]
    have h : Identity.refl q.hom ≫ src q.hom = 𝟙 _ := by
      rw [src, ← Category.assoc, Identity.refl_over]
      exact pullback.lift_fst _ _ _
    rw [h, Category.comp_id])

theorem enter_project : enter f ≫ project f = f.left := by
  have c : enter f ≫ path f = f.left ≫ Identity.refl q.hom := pullback.lift_snd _ _ _
  have e : Identity.refl q.hom ≫ tgt q.hom = 𝟙 _ := by
    rw [tgt, ← Category.assoc, Identity.refl_over]
    exact pullback.lift_snd _ _ _
  rw [project, ← Category.assoc, c, Category.assoc, e, Category.comp_id]

theorem arg_trivial [Fibration q.hom] : trivialFibrations _ (arg f) :=
  (trivialFibrations _).of_isPullback (IsPullback.of_hasPullback _ _).flip (src_trivial _)

theorem project_fibration [Fibration p.hom] [Fibration q.hom] : Fibration (project f) := by
  rw [fibration_iff, ← trivialCofibrations_rlp]
  intro A C i hi
  obtain ⟨_,_⟩ := (mem_trivialCofibrations_iff _).mp hi
  constructor
  intro a b sq
  have s : CommSq (a ≫ arg f) i p.hom (b ≫ q.hom) := by
    constructor
    rw [Category.assoc, arg_project, ← Category.assoc, sq.w, Category.assoc]
  let k := pullback.lift (s.lift ≫ f.left) b (by rw [Category.assoc, Over.w, s.fac_right])
  have kl : k ≫ Identity.left q.hom = s.lift ≫ f.left := pullback.lift_fst _ _ _
  have kr : k ≫ Identity.right q.hom = b := pullback.lift_snd _ _ _
  have c : arg f ≫ f.left = path f ≫ src q.hom := pullback.condition
  have t : CommSq (a ≫ path f) i (Identity.eval q.hom) k := by
    constructor
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc i]
      change (a ≫ path f) ≫ src q.hom = i ≫ k ≫ Identity.left q.hom
      rw [kl, ← Category.assoc i, s.fac_left, Category.assoc, Category.assoc, c]
    · rw [Category.assoc, Category.assoc i]
      change (a ≫ path f) ≫ tgt q.hom = i ≫ k ≫ Identity.right q.hom
      rw [kr, Category.assoc]
      exact sq.w
  have : Fibration (Identity.eval q.hom) := Identity.fibration _ _ _ _
  let d : C ⟶ graph f := pullback.lift s.lift t.lift (by
    change s.lift ≫ f.left = t.lift ≫ src q.hom
    rw [src, ← Category.assoc, t.fac_right, kl])
  have da : d ≫ arg f = s.lift := pullback.lift_fst _ _ _
  have dp : d ≫ path f = t.lift := pullback.lift_snd _ _ _
  refine CommSq.HasLift.mk' ⟨d,?_,?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc]
      exact (congrArg (i ≫ ·) da).trans s.fac_left
    · rw [Category.assoc]
      exact (congrArg (i ≫ ·) dp).trans t.fac_left
  · rw [project, ← Category.assoc, dp, tgt, ← Category.assoc, t.fac_right, kr]

theorem comparison [Fibration p.hom] [Fibration q.hom] (x : X ⟶ B) :
    trivialFibrations _ (pullback.fst (pullback.snd x q.hom) (project f)) ↔
      WeakEquivalence ((act f).app (Over.mk x)).left := by
  let u := (act f).app (Over.mk x)
  let a := pullback.fst (pullback.snd x q.hom) (project f)
  let b := pullback.snd (pullback.snd x q.hom) (project f)
  have e : a ≫ pullback.snd x q.hom = b ≫ project f := pullback.condition
  let h := (IsPullback.of_hasPullback (pullback.snd x q.hom) (project f)).flip.paste_vert
    (IsPullback.of_hasPullback x q.hom).flip
  let z := a ≫ pullback.fst x q.hom
  have c : (b ≫ arg f) ≫ p.hom = z ≫ x := by rw [Category.assoc, arg_project]; exact h.w
  let k := pullback.lift z (b ≫ arg f) c.symm
  have kl : k ≫ pullback.fst x p.hom = z := pullback.lift_fst _ _ _
  have kr : k ≫ pullback.snd x p.hom = b ≫ arg f := pullback.lift_snd _ _ _
  have t : IsPullback b k (arg f) (pullback.snd x p.hom) := by
    refine IsPullback.of_bot ?_ kr.symm (IsPullback.of_hasPullback _ _).flip
    rw [kl, arg_project]
    exact h
  have tk : trivialFibrations _ k := (trivialFibrations _).of_isPullback t (arg_trivial f)
  have : WeakEquivalence k := (weakEquivalence_iff _).mpr tk.2
  have ul : u.left ≫ pullback.fst x q.hom = pullback.fst x p.hom := act_first f _
  have ur : u.left ≫ pullback.snd x q.hom = pullback.snd x p.hom ≫ f.left := act_second f _
  let j := pullback.lift u.left (pullback.snd x p.hom ≫ enter f)
    (by rw [Category.assoc, enter_project, ur])
  have ja : j ≫ a = u.left := pullback.lift_fst _ _ _
  have jb : j ≫ b = pullback.snd x p.hom ≫ enter f := pullback.lift_snd _ _ _
  have jk : j ≫ k = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, kl, Category.id_comp]
      unfold z
      rw [← Category.assoc, ja, ul]
    · have w : enter f ≫ arg f = 𝟙 _ := pullback.lift_fst _ _ _
      rw [Category.assoc, kr, ← Category.assoc, jb, Category.assoc, w, Category.comp_id,
        Category.id_comp]
  have : WeakEquivalence j := weakEquivalence_of_postcomp_of_fac jk
  have := project_fibration f
  have ha : Fibration a := (fibration_iff _).mpr ((fibrations _).of_isPullback
    (IsPullback.of_hasPullback _ _).flip (mem_fibrations _))
  change trivialFibrations _ a ↔ WeakEquivalence u.left
  rw [mem_trivialFibrations_iff, and_iff_right ha, ← ja, weakEquivalence_precomp_iff]

end Fibers
end RSTT.Triangulated
