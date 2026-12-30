import TriangulatedModel.RowProducts

/-!
# A substitution-stable extension operation in a slice

For a comparison between rowwise families, the object of all lifting
problems is a pullback of two relative powers. A single diagonal in
the universal square yields diagonals commuting with every parameter
substitution. The family over the target may be dependent.
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived Simplicial
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
attribute [local instance] kanQuillenModelCategory

namespace RowProducts
open Universe.Split
variable {B X Y : Cubes.{u}} {p q : Over B} (i : p ⟶ q) (g : X ⟶ Y) {x y : Over B}

def inclusion : tensor p ⟶ tensor q := Functor.whiskerRight (act i) (Over.forget B)
def res : space q ⟶ space p := conjugateEquiv (adjoint q) (adjoint p) (inclusion i)

theorem transpose (f : (tensor q).obj x ⟶ Y) :
    (adjoint p).homEquiv x Y ((inclusion i).app x ≫ f) =
      (adjoint q).homEquiv x Y f ≫ (res i).app Y := by
  rw [Adjunction.homEquiv_unit,Adjunction.homEquiv_unit,Category.assoc,(res i).naturality,
    ← Category.assoc, res, unit_conjugateEquiv (adjoint q) (adjoint p), Category.assoc,
    CategoryTheory.Functor.map_comp]

abbrev problems := pullback ((space p).map g) ((res i).app Y)
abbrev branch : problems i g ⟶ (space p).obj X := pullback.fst _ _
abbrev motive : problems i g ⟶ (space q).obj Y := pullback.snd _ _

def top : (tensor p).obj (problems i g) ⟶ X := ((adjoint p).homEquiv _ _).symm (branch i g)
def bottom : (tensor q).obj (problems i g) ⟶ Y := ((adjoint q).homEquiv _ _).symm (motive i g)

theorem universal : CommSq (top i g) ((inclusion i).app _) g (bottom i g) := by
  constructor
  apply ((adjoint p).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right,transpose,top,bottom,
    Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact pullback.condition

variable (t : ∀ z, trivialCofibrations _ ((inclusion i).app z))
include t in
theorem solvable [Fibration g] : (universal i g).HasLift := by
  have := MorphismProperty.hasLiftingProperty_of_wfs _ _ (t (problems i g)) (mem_fibrations g)
  infer_instance

variable {a : (tensor p).obj x ⟶ X} {c : (tensor q).obj x ⟶ Y}
  (s : CommSq a ((inclusion i).app x) g c)

def classify : x ⟶ problems i g :=
  pullback.lift ((adjoint p).homEquiv _ _ a) ((adjoint q).homEquiv _ _ c) (by
    rw [← Adjunction.homEquiv_naturality_right,← transpose,s.w])

theorem fst :
    classify i g s ≫ branch i g = (adjoint p).homEquiv _ _ a := pullback.lift_fst _ _ _

theorem snd :
    classify i g s ≫ motive i g = (adjoint q).homEquiv _ _ c := pullback.lift_snd _ _ _

theorem top_subst : (tensor p).map (classify i g s) ≫ top i g = a := by
  rw [top,← Adjunction.homEquiv_naturality_left_symm,fst,Equiv.symm_apply_apply]

theorem bottom_subst : (tensor q).map (classify i g s) ≫ bottom i g = c := by
  rw [bottom,← Adjunction.homEquiv_naturality_left_symm,snd,Equiv.symm_apply_apply]

variable [Fibration g]

def solve (t : ∀ z, trivialCofibrations _ ((inclusion i).app z)) :
    (tensor q).obj x ⟶ X :=
  let := solvable i g t
  (tensor q).map (classify i g s) ≫ (universal i g).lift

theorem solve_top (t : ∀ z, trivialCofibrations _ ((inclusion i).app z)) :
    (inclusion i).app x ≫ solve i g s t = a := by
  let := solvable i g t
  rw [solve,← Category.assoc,← (inclusion i).naturality,Category.assoc,
    (universal i g).fac_left,top_subst]

theorem solve_bottom (t : ∀ z, trivialCofibrations _ ((inclusion i).app z)) :
    solve i g s t ≫ g = c := by
  let := solvable i g t
  rw [solve,Category.assoc,(universal i g).fac_right,bottom_subst]

variable (j : y ⟶ x) {a' : (tensor p).obj y ⟶ X} {c' : (tensor q).obj y ⟶ Y}
    (s' : CommSq a' ((inclusion i).app y) g c')

omit [Fibration g] in
theorem classify_subst (ha : a' = (tensor p).map j ≫ a) (hc : c' = (tensor q).map j ≫ c) :
    classify i g s' = j ≫ classify i g s := by
  apply pullback.hom_ext
  · rw [fst,Category.assoc,fst,ha,Adjunction.homEquiv_naturality_left]
  · rw [snd,Category.assoc,snd,hc,Adjunction.homEquiv_naturality_left]

theorem solve_subst (ha : a' = (tensor p).map j ≫ a) (hc : c' = (tensor q).map j ≫ c)
    (t : ∀ z, trivialCofibrations _ ((inclusion i).app z)) :
    solve i g s' t = (tensor q).map j ≫ solve i g s t := by
  rw [solve,solve,classify_subst i g s j s' ha hc,CategoryTheory.Functor.map_comp,Category.assoc]

end RowProducts
end RSTT.Triangulated.Context
