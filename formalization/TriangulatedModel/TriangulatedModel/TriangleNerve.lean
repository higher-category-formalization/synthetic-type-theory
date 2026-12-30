import TriangulatedModel.SortTerm
import TriangulatedModel.OrderNerve

/-!
# The represented two-simplex and the two ordered coordinates

The rank of two bits is their sum. Reading the two cuts of the rank
recovers join and meet, so the calculation works on an unsorted pair.
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] kanQuillenModelCategory


namespace A2
open RSTT.Triangulated.Simplicial

def highCut : Fin 3 →o Fin 2 :=
  ⟨fun i => if i.val < 1 then 0 else 1,by intro i j h; dsimp only; split_ifs <;> omega⟩
def lowCut : Fin 3 →o Fin 2 :=
  ⟨fun i => if i.val < 2 then 0 else 1,by intro i j h; dsimp only; split_ifs <;> omega⟩

def count (i j : Fin 2) : Fin 3 := ⟨i.val + j.val, by omega⟩

theorem count_high : ∀ i j, highCut (count i j) = i ⊔ j := by decide
theorem count_low : ∀ i j, lowCut (count i j) = i ⊓ j := by decide
theorem cuts_count : ∀ i, count (highCut i) (lowCut i) = i := by decide

abbrev twoSimplex := nerve.{u} (Fin 3)
abbrev upper : twoSimplex.{u} ⟶ interval := post highCut
abbrev lowerCut : twoSimplex.{u} ⟶ interval := post lowCut

def countMap {P : Shape} (i j : Interval.Value.{u} P) : P.points →o Fin 3 where
  toFun z := count (i.down z) (j.down z)
  monotone' := by
    intro z w h
    have a := i.down.monotone h
    have b := j.down.monotone h
    change (count _ _).val ≤ (count _ _).val
    exact Nat.add_le_add a b

variable {X Y : Cubes.{u}} (i j : X ⟶ interval)

def rank : X ⟶ twoSimplex where
  app P :=
    { app := fun d => ↾fun x => ULift.up.{u} (countMap (read i P d x) (read j P d x))
      naturality := by
        intro d e a
        ext x
        apply ULift.ext
        exact congrArg₂ (countMap (P := P.unop))
          (ConcreteCategory.congr_hom ((i.app P).naturality a) x)
          (ConcreteCategory.congr_hom ((j.app P).naturality a) x) }
  naturality := by
    intro P Q f
    ext d x
    apply ULift.ext
    exact congrArg₂ (countMap (P := Q.unop))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (i.naturality f) d) x)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (j.naturality f) d) x)

theorem rank_pull (f : Y ⟶ X) : f ≫ rank i j = rank (f ≫ i) (f ≫ j) := rfl

@[reassoc] theorem rank_first : rank i j ≫ upper = join i j := by
  ext P d x
  apply ULift.ext
  apply OrderHom.ext
  funext z
  exact count_high _ _

@[reassoc] theorem rank_second : rank i j ≫ lowerCut = meet i j := by
  ext P d x
  apply ULift.ext
  apply OrderHom.ext
  funext z
  exact count_low _ _

theorem cuts (f : X ⟶ twoSimplex) : rank (f ≫ upper) (f ≫ lowerCut) = f := by
  ext P d x
  apply ULift.ext
  apply OrderHom.ext
  funext z
  exact cuts_count _

theorem cuts_ext {f g : X ⟶ twoSimplex}
    (l : f ≫ upper = g ≫ upper) (r : f ≫ lowerCut = g ≫ lowerCut) : f = g := by
  exact (cuts f).symm.trans ((congrArg₂ rank l r).trans (cuts g))

theorem ordered_cuts : meet lowerCut.{u} upper = lowerCut := by
  ext P d x
  apply ULift.ext
  apply OrderHom.ext
  funext z
  exact (by decide : ∀ i, lowCut i ⊓ highCut i = lowCut i) _

end A2
end RSTT.Triangulated.Context
