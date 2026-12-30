import CubicalReflection.Resolution
import HigherToposTheory.Chapter1.HomotopyPullback

/-! The derived left exactness statement uses homotopy pullbacks of the
injective model on cubical diagrams, including nonfibrant inputs. -/

open CategoryTheory Limits HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen

namespace TinyInterval.Derived
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

namespace Rows
variable {I : Type} [SmallCategory I] {A B C D : I ⥤ SSet.{u}}
   {a : A ⟶ B} {b : A ⟶ C} {p : B ⟶ D} {q : C ⟶ D}

theorem component (p : B ⟶ D) (h : Fibration p) (i : I) : Fibration (p.app i) := by
  rw [fibration_iff]
  have k := (fibration_iff p).mp h
  rw [(classes I).fib] at k
  exact injectiveFibrations_le_projectiveFibrations I SSet.{u} _ k i

theorem fibrant (B : I ⥤ SSet.{u}) (h : IsFibrant B) (i : I) : IsFibrant (B.obj i) :=
  (isFibrant_iff_of_isTerminal ((terminal.from B).app i)
    (terminalIsTerminal.isTerminalObj ((evaluation I SSet.{u}).obj i) _)).mpr
      (component _ ((isFibrant_iff _).mp h) i)

def atIndex (R : FibrantCospanResolution p q) (i : I) :
    FibrantCospanResolution (p.app i) (q.app i) where
  base := R.base.obj i
  left := R.left.obj i
  right := R.right.obj i
  f := R.f.app i
  g := R.g.app i
  k := R.k.app i
  i := R.i.app i
  j := R.j.app i
  i_f := NatTrans.congr_app R.i_f i
  j_g := NatTrans.congr_app R.j_g i
  fibrant_base := fibrant _ R.fibrant_base i
  fibration_f := component _ R.fibration_f i
  fibration_g := component _ R.fibration_g i
  weakEquivalence_k := (weak_iff _).mp R.weakEquivalence_k i
  weakEquivalence_i := (weak_iff _).mp R.weakEquivalence_i i
  weakEquivalence_j := (weak_iff _).mp R.weakEquivalence_j i

theorem test (s : CommSq a b p q) : IsHomotopyPullback s ↔
    ∀ i, IsHomotopyPullback (s.map ((evaluation I SSet).obj i)) := by
  let R := FibrantCospanResolution.ofCospan p q
  rw [isHomotopyPullback_iff s R, weak_iff]
  apply forall_congr'
  intro i
  let ev := (evaluation I SSet.{u}).obj i
  let t := (IsPullback.of_hasPullback R.f R.g).map ev
  have eq : (R.comparison s).app i ≫ t.isoPullback.hom = (atIndex R i).comparison (s.map ev) := by
    apply pullback.hom_ext
    · rw [Category.assoc, t.isoPullback_hom_fst]
      exact (NatTrans.congr_app (R.comparison_fst s) i).trans
        ((atIndex R i).comparison_fst (s.map ev)).symm
    · rw [Category.assoc, t.isoPullback_hom_snd]
      exact (NatTrans.congr_app (R.comparison_snd s) i).trans
        ((atIndex R i).comparison_snd (s.map ev)).symm
  rw [isHomotopyPullback_iff _ (atIndex R i), ← eq, weakEquivalence_postcomp_iff]

end Rows

variable {A B C D : Cubes.{u}} {a : A ⟶ B} {b : A ⟶ C} {p : B ⟶ D} {q : C ⟶ D}

theorem restrict_pullback (s : CommSq a b p q) (h : IsHomotopyPullback s) :
    IsHomotopyPullback (s.map restrict) :=
  (Rows.test _).mpr fun i => (Rows.test _).mp h (Shape.incl.op.obj i)

abbrev replaceSpan (p : B ⟶ D) (q : C ⟶ D) :=
  FibrantCospanResolution.ofCospan (restrict.map p) (restrict.map q)

/-- The comparison to the pullback of the resolved cospan represents the
reflected cone point. All four arrows back into the cubical model are
given by the adjunction on the indexing shapes. -/
theorem reflected_cone (s : CommSq a b p q) (h : IsHomotopyPullback s)
    (R : FibrantCospanResolution (restrict.map p) (restrict.map q)) :
    WeakEquivalence (R.comparison (s.map restrict)) ∧
    IsFibrant (embed.obj (pullback R.f R.g)) ∧
    IsHomotopyPullback ((IsPullback.of_hasPullback R.f R.g).map embed).toCommSq := by
  have := R.fibrant_base
  have := R.fibration_f
  have := R.fibration_g
  have hb := isFibrant_of_fibration R.g
  have hf := preserve_fib inclusion_quillen R.f
  have hg := preserve_fibrant inclusion_quillen R.right
  have hd := preserve_fibrant inclusion_quillen R.base
  have ht := (IsPullback.of_hasPullback R.f R.g).map embed
  have : Fibration (embed.map (pullback.snd R.f R.g)) := by
    rw [fibration_iff]
    exact (fibrations _).of_isPullback ht (mem_fibrations (embed.map R.f))
  exact ⟨(isHomotopyPullback_iff _ R).mp (restrict_pullback s h),
    isFibrant_of_fibration (embed.map (pullback.snd R.f R.g)),
    isHomotopyPullback_of_isPullback ht (.inl ⟨hd,hg⟩)⟩

def reflected_terminal :
    IsTerminal (embed.obj (⊤_ Simplices.{u})) :=
  terminalIsTerminal.isTerminalObj embed _

end
end TinyInterval.Derived
