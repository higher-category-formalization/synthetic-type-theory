import DependentTransfer.Pair

namespace RSTT.Simplicial.Split.External.DepTransfer
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
open Segal.Yoneda
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
set_option maxRecDepth 4096

open CategoryTheory YonedaArrowComparison
open LeanFormalizations.Quasicategories HigherToposTheory

/-- Precompose the family with an arbitrary external functor from this coslice.
The target and its family need not be defined uniformly in a. -/
theorem along (I J : Input.{u}) (a : Hom terminal I.X) (hp : IsReedyLeftFibration (map J.p))
    (g : arrows (obj I.X) (Native.vertex a) ⟶ obj J.X) :
    IsIso (toKanHomotopyCategory.map (verticalSlicePointEvaluation (map J.p) g
      (constantArrowPoint (obj I.X) (Native.vertex a)))) :=
  let k := Native.read ((presentation I a).hom ≫ g)
  VerticalSlice.transfer_iso J.p k (center I a) (ev I J a k) (sections I J a k)
    (Single.natural (U I a) (J.atMap k)) (evalAt I J a k) (equivalence I J a hp k)
    (presentation I a) g _ (Native.read_map _).symm (unit_eq I a)

def ambient {Z : Double.{u}} (h : IsReedyFibrant (obj Z)) : Input.{u} :=
  ⟨Z,Z,h,.id _,isReedyFibration_of_isIso (𝟙 (obj Z))⟩

theorem fibrant (I : Input.{u}) (a : Hom terminal I.X) :
    IsReedyFibrant (arrows (obj I.X) (Native.vertex a)) := by
  refine isReedyFibrant_of_isReedyFibration (isReedyFibration_of_isIso (presentation I a).inv) ?_
  exact (isReedyFibration_iff_isReedyFibrant_of_isTerminal Restriction.terminalObject
    (map (U I a).projection)).mp (pull_fibration _ _ (U I a).d.ok)

variable {E Z D : BisimplicialSet.{u}}

theorem arrowBase (hz : IsReedyFibrant Z) (a : Vertex Z) :
    IsReedyFibrant (arrows Z a) := by
  obtain ⟨Y,rfl⟩ : ∃ Y : Double.{u}, obj Y = Z := ⟨_,Native.presented Z⟩
  obtain ⟨b,rfl⟩ : ∃ b : Hom terminal Y, Native.vertex b = a := ⟨_,Native.at_vertex a⟩
  exact fibrant (ambient hz) b

def Comparison : Prop :=
  ∀ (I J : Input.{u}) (a : Hom terminal I.X), IsReedyLeftFibration (map J.p) →
    ∀ g : arrows (obj I.X) (Native.vertex a) ⟶ obj J.X,
      IsIso (toKanHomotopyCategory.map (verticalSlicePointEvaluation (map J.p) g
        (constantArrowPoint (obj I.X) (Native.vertex a))))

theorem alongWeakBy (proofOf : Comparison.{u}) (hz : IsReedyFibrant Z) (a : Vertex Z) (hd : IsReedyFibrant D)
    {p : E ⟶ D} (hp : IsReedyLeftFibration p) (g : arrows Z a ⟶ D) :
    simplicialGeometricWeakEquivalences
      (verticalSlicePointEvaluation p g (constantArrowPoint Z a)) := by
  obtain ⟨Y,rfl⟩ : ∃ Y : Double.{u}, obj Y = Z := ⟨_, Native.presented Z⟩
  obtain ⟨b,rfl⟩ : ∃ b : Hom terminal Y, Native.vertex b = a := ⟨_,Native.at_vertex a⟩
  obtain ⟨W,rfl⟩ : ∃ W : Double.{u}, obj W = D := ⟨_,Native.presented D⟩
  obtain ⟨F,rfl⟩ : ∃ F : Double.{u}, obj F = E := ⟨_,Native.presented E⟩
  obtain ⟨q,rfl⟩ : ∃ q : Hom F W, map q = p := ⟨_,Native.read_map p⟩
  exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).mpr
    (proofOf (ambient hz) ⟨W,F,hd,q,hp.1⟩ b hp g)

theorem alongWeak (hz : IsReedyFibrant Z) (a : Vertex Z) (hd : IsReedyFibrant D)
    {p : E ⟶ D} (hp : IsReedyLeftFibration p) (g : arrows Z a ⟶ D) :
    simplicialGeometricWeakEquivalences
      (verticalSlicePointEvaluation p g (constantArrowPoint Z a)) :=
  alongWeakBy along hz a hd hp g

theorem alongTrivial (hz : IsReedyFibrant Z) (a : Vertex Z) (hd : IsReedyFibrant D)
    {p : E ⟶ D} (hp : IsReedyLeftFibration p) (g : arrows Z a ⟶ D) :
    (MorphismProperty.monomorphisms SSet).rlp
      (verticalSlicePointEvaluation p g (constantArrowPoint Z a)) := by
  let _ := RelativeYoneda.point_fibration hp.1 g (constantArrowPoint Z a)
  exact (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).mpr
    (alongWeak hz a hd hp g)

abbrev evaluation (a : Vertex Z) (p : E ⟶ arrows Z a) :=
  verticalSlicePointEvaluation p (𝟙 _) (constantArrowPoint Z a)

/-- Dependent Yoneda, for the actual vertical space of sections over a single coslice. -/
theorem yoneda (hz : IsReedyFibrant Z) (a : Vertex Z)
    {p : E ⟶ arrows Z a} (hp : IsReedyLeftFibration p) :
    (MorphismProperty.monomorphisms SSet).rlp (evaluation a p) :=
  alongTrivial hz a (arrowBase hz a) hp (𝟙 _)

end
end RSTT.Simplicial.Split.External.DepTransfer
