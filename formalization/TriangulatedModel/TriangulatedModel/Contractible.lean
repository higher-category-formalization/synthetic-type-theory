import TriangulatedModel.Contraction

/-!
# Contractible fibers detect trivial fibrations

Both endpoints of the pulled path display are trivial fibrations.
A contraction connects the endomorphism factoring through the center
to the identity. The display itself is a retract of that endomorphism.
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

namespace Contracts

variable {X Y E B : Cubes.{u}} (p : E ⟶ B)
    {z : Y ⟶ E} {d : Y ⟶ X} {x : X ⟶ B}

theorem contract [Fibration p] (s : IsPullback z d p x) (c : X ⟶ E) (e : c ≫ p = x)
    (H : Y ⟶ Identity.Path p) (hs : H ≫ src p = d ≫ c) (ht : H ≫ tgt p = z) :
    trivialFibrations _ d := by
  let t := IsPullback.of_hasPullback (src p) z
  let a := pullback.fst (src p) z
  let b := pullback.snd (src p) z
  have ab : a ≫ src p = b ≫ z := t.w
  have w : a ≫ tgt p ≫ p = (b ≫ d) ≫ x := by
    rw [← src_base, ← Category.assoc, ab, Category.assoc, s.w, Category.assoc]
  let r := s.lift (a ≫ tgt p) (b ≫ d) ((Category.assoc _ _ _).trans w)
  have rz : r ≫ z = a ≫ tgt p := s.lift_fst _ _ _
  have rd : r ≫ d = b ≫ d := s.lift_snd _ _ _
  have tr : IsPullback a r (tgt p) z := by
    refine IsPullback.of_bot ?_ rz.symm s
    rw [rd, ← src_base]
    exact t.paste_vert s
  have wb : WeakEquivalence b :=
    (weakEquivalence_iff _).mpr ((trivialFibrations _).of_isPullback t (src_trivial p)).2
  have wr : WeakEquivalence r :=
    (weakEquivalence_iff _).mpr ((trivialFibrations _).of_isPullback tr (tgt_trivial p)).2
  let k := s.lift c (𝟙 X) (e.trans (Category.id_comp _).symm)
  have kz : k ≫ z = c := s.lift_fst _ _ _
  have kd : k ≫ d = 𝟙 X := s.lift_snd _ _ _
  let u := t.lift H (d ≫ k) (by rw [Category.assoc, kz, hs])
  have ua : u ≫ a = H := t.lift_fst _ _ _
  have ub : u ≫ b = d ≫ k := t.lift_snd _ _ _
  have ur : u ≫ r = 𝟙 Y := by
    apply s.hom_ext
    · rw [Category.assoc, rz, ← Category.assoc, ua, ht, Category.id_comp]
    · rw [Category.assoc, rd, ← Category.assoc, ub, Category.assoc, kd,
        Category.comp_id, Category.id_comp]
  have : WeakEquivalence u := weakEquivalence_of_postcomp_of_fac ur
  have : WeakEquivalence (d ≫ k) := ub ▸ inferInstanceAs (WeakEquivalence (u ≫ b))
  let re : RetractArrow d (d ≫ k) :=
    { i := Arrow.homMk (𝟙 Y) k (Category.id_comp _)
      r := Arrow.homMk (𝟙 Y) d (by change 𝟙 Y ≫ d = (d ≫ k) ≫ d; rw [Category.id_comp, Category.assoc, kd, Category.comp_id])
      retract := by
        ext : 1
        · exact Category.id_comp _
        · exact kd }
  exact ⟨(fibrations _).of_isPullback s (mem_fibrations p),
    (weakEquivalences _).of_retract re (mem_weakEquivalences _)⟩

theorem sound [Fibration p] (s : IsPullback z d p x) (a : X ⟶ object p)
    (e : a ≫ display p = x) : trivialFibrations _ d := by
  let c := a ≫ center p
  have h : c ≫ p = x := (Category.assoc _ _ _).trans e
  let m := pullback.lift (d ≫ c) z (by rw [Category.assoc, h, s.w])
  have ml : m ≫ Identity.left p = d ≫ c := pullback.lift_fst _ _ _
  have mr : m ≫ Identity.right p = z := pullback.lift_snd _ _ _
  let n := pullback.lift d m ml.symm
  have nm : n ≫ pullback.snd c (Identity.left p) = m := pullback.lift_snd _ _ _
  let F := Products.evaluate (Identity.left p) (Identity.eval p) c a rfl
  have f : F ≫ Identity.eval p = pullback.snd c (Identity.left p) :=
    Products.evaluate_over _ _ _ _ _
  apply contract p s c h (n ≫ F)
  · unfold src
    rw [Category.assoc, ← Category.assoc F, f, ← Category.assoc, nm, ml]
  · unfold tgt
    rw [Category.assoc, ← Category.assoc F, f, ← Category.assoc, nm, mr]

theorem criterion [Fibration p] (x : X ⟶ B) :
    (∃ a : X ⟶ object p, a ≫ display p = x) ↔ trivialFibrations _ (pullback.fst x p) := by
  constructor
  · rintro ⟨a,e⟩
    exact sound p (IsPullback.of_hasPullback _ _).flip a e
  · intro h
    obtain ⟨_,_⟩ := (mem_trivialFibrations_iff _).mp (trivial p h)
    have : Cofibration (initial.to X) := (cof_iff _).mpr inferInstance
    let t : CommSq (initial.to _) (initial.to X) (pullback.fst x (display p)) (𝟙 X) :=
      ⟨initialIsInitial.hom_ext _ _⟩
    exact ⟨t.lift ≫ pullback.snd _ _, by
      rw [Category.assoc, ← pullback.condition, ← Category.assoc, t.fac_right, Category.id_comp]⟩

end Contracts
end RSTT.Triangulated
