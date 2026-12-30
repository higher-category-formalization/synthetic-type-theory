import TriangulatedModel.LocalizationEquivalence

/-!
# The relative simpliciality predicate under substitution

We characterize a trivial fibration after reindexing by lifting
in the original slice over all names factoring through a parameter.
This permits use of arbitrary squares of pullbacks.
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


namespace Simplicial.Family
open Universe.Split
variable {S T A C : Cubes.{u}} (r p : Over S) (f : T ⟶ S)

section

variable {m n : Over S} (g : m ⟶ n)

abbrev atMap := ((act g).app (Over.mk f)).left

def LiftsOver : Prop :=
  ∀ ⦃A C : Cubes.{u}⦄ (i : A ⟶ C) [Mono i] (a : A ⟶ m.left) (b : C ⟶ n.left)
    (t : C ⟶ T), b ≫ n.hom = t ≫ f → a ≫ g.left = i ≫ b →
    ∃ c : C ⟶ m.left, i ≫ c = a ∧ c ≫ g.left = b

theorem parametric : trivialFibrations _ (atMap f g) ↔ LiftsOver f g := by
  have sq := act_square g (Over.mk f)
  constructor
  · intro h K L i hi a b t e w
    obtain ⟨_,_⟩ := (mem_trivialFibrations_iff _).mp h
    have := (cof_iff i).mpr hi
    let y := pullback.lift t b e.symm
    have l : y ≫ second (Over.mk f) n = b := pullback.lift_snd _ _ _
    let x := sq.lift a (i ≫ y) (by rw [Category.assoc,l,w])
    have r : x ≫ second (Over.mk f) m = a := sq.lift_fst _ _ _
    have s : CommSq x i (atMap f g) y := ⟨sq.lift_snd _ _ _⟩
    refine ⟨s.lift ≫ second (Over.mk f) m,?_,?_⟩
    · rw [← Category.assoc,s.fac_left,r]
    · rw [Category.assoc,sq.w,← Category.assoc]
      exact (congrArg (· ≫ second (Over.mk f) n) s.fac_right).trans l
  · intro h
    rw [← cofibrations_rlp]
    intro K L i hi
    have := (cof_iff _).mp ((cofibration_iff _).mpr hi)
    constructor
    intro a b s
    obtain ⟨c,l,w⟩ := h i (a ≫ second (Over.mk f) m) (b ≫ second (Over.mk f) n)
      (b ≫ first (Over.mk f) n) (by
        rw [Category.assoc,Category.assoc]
        exact congrArg (b ≫ ·) pullback.condition.symm) (by
        rw [Category.assoc,sq.w,← Category.assoc]
        exact (congrArg (· ≫ second (Over.mk f) n) s.w).trans (Category.assoc _ _ _))
    refine CommSq.HasLift.mk' ⟨sq.lift c b w,?_,sq.lift_snd _ _ _⟩
    apply sq.hom_ext
    · rw [Category.assoc,sq.lift_fst,l]
    · rw [Category.assoc,sq.lift_snd]
      exact s.w.symm

end

def ExtendsOver : Prop :=
  ∀ ⦃x y : Over S⦄ (j : x ⟶ y) [Mono j.left] (t : y.left ⟶ T), y.hom = t ≫ f →
    Extends r p j

theorem extends_iff :
    trivialFibrations _ (atMap f (const r p)) ↔ ExtendsOver r p f := by
  rw [parametric]
  constructor
  · intro h x y j m t ht a b l w e
    let M : x ⟶ p := Over.homMk a l
    let n : (product r).obj y ⟶ p := Over.homMk b (w.trans pullback.condition)
    let z := (adj r).homEquiv _ _ n
    have eq := (compare r p j M n).mpr e
    obtain ⟨c,d,v⟩ := h j.left M.left z.left t ((Over.w z).trans ht)
      (congrArg (fun u => Over.Hom.left u) eq)
    let g : y ⟶ p := Over.homMk c (by
      rw [← Over.w (const r p), ← Category.assoc, v, Over.w])
    exact ⟨g.left,d,(constant r p g n).mp (Over.OverMorphism.ext v),Over.w g⟩
  · intro h K L i hi a b t ht w
    let y := Over.mk (b ≫ (maps r p).hom)
    let x := Over.mk (i ≫ y.hom)
    let j : x ⟶ y := Over.homMk i rfl
    let m : x ⟶ p := Over.homMk a (by
      rw [← Over.w (const r p), ← Category.assoc a,w, Category.assoc]
      rfl)
    let v : y ⟶ maps r p := Over.homMk b rfl
    let n := ((adj r).homEquiv _ _).symm v
    have e : m ≫ const r p = j ≫ (adj r).homEquiv _ _ n := by
      unfold n
      rw [Equiv.apply_symm_apply]
      exact Over.OverMorphism.ext w
    have : Mono j.left := hi
    obtain ⟨c,l,u,g⟩ := h j t ht m.left n.left (Over.w m)
      ((Over.w n).trans pullback.condition.symm) ((compare r p j m n).mp e)
    let z : y ⟶ p := Over.homMk c g
    have d : z ≫ const r p = v :=
      ((constant r p z n).mpr u).trans (Equiv.apply_symm_apply _ _)
    exact ⟨c,l,congrArg (fun t => Over.Hom.left t) d⟩

end Simplicial.Family
end RSTT.Triangulated
