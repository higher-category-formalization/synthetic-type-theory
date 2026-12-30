import TriangulatedModel.Represent

/-!
# Quillen comparisons

These tests use the injective model on shapes and Kan–Quillen on
vertical spaces. The discrete modality preserves weak equivalences
without requiring its output to be injectively fibrant.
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

open MonoidalCategory

theorem constant_quillen : IsQuillenAdjunction constantPoint.{u} := by
  constructor
  · intro K L i h
    rw [(classes _).cof]
    exact fun _ => h
  · intro K L i h
    change cofibrations _ _ ∧ weakEquivalences _ _
    rw [(classes _).cof, (classes _).weak]
    exact ⟨fun _ => h.1, fun _ => h.2⟩

theorem point_quillen : IsQuillenAdjunction pointCodiscrete.{u} := by
  constructor
  · intro X Y f h
    rw [(classes _).cof] at h
    exact h (op star)
  · intro X Y f h
    change cofibrations _ _ ∧ weakEquivalences _ _ at h
    rw [(classes _).cof, (classes _).weak] at h
    exact ⟨h.1 (op star), h.2 (op star)⟩

theorem flat_quillen : IsQuillenAdjunction discreteSharp.{u} := by
  constructor
  · intro X Y i hi
    exact constant_quillen.map_cofibration _ (point_quillen.map_cofibration _ hi)
  · intro X Y i hi
    exact constant_quillen.map_trivialCofibration _ (point_quillen.map_trivialCofibration _ hi)

theorem reverse_quillen : IsQuillenAdjunction oppositeSelf.{u} := by
  constructor
  · intro X Y f h
    rw [(classes _).cof] at h ⊢
    exact fun P => h (reverse.op.obj P)
  · intro X Y f h
    change cofibrations _ _ ∧ weakEquivalences _ _ at h ⊢
    rw [(classes _).cof, (classes _).weak] at h ⊢
    exact ⟨fun P => h.1 (reverse.op.obj P), fun P => h.2 (reverse.op.obj P)⟩

private theorem whisker_mono {A B : SSet.{u}} (f : A ⟶ B) (K : SSet.{u}) (h : Mono f) :
    Mono (K ◁ f) := by
  rw [NatTrans.mono_iff_mono_app] at h ⊢
  intro d
  rw [mono_iff_injective]
  intro x y e
  change (x.1, f.app d x.2) = (y.1, f.app d y.2) at e
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
  exact Prod.ext e₁ ((mono_iff_injective _).mp (h d) e₂)

theorem parameters_quillen (X : Cubes.{u}) : IsQuillenAdjunction (parameters X) := by
  constructor
  · intro A B i h
    rw [(classes _).cof]
    exact fun P => whisker_mono i (X.obj P) h
  · intro A B i h
    have ha : SSet.anodyneExtensions i :=
      (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).mpr h
    have lift (P : Shapeᵒᵖ) :=
      (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).mp
        (ha.whiskerLeft (X.obj P))
    change cofibrations _ _ ∧ weakEquivalences _ _
    rw [(classes _).cof, (classes _).weak]
    exact ⟨fun P => (lift P).1, fun P => (lift P).2⟩

theorem mapping_fibration (X : Cubes.{u}) {E B : Cubes.{u}} (p : E ⟶ B) [Fibration p] :
    Fibration ((mapping X).map p) := by
  rw [fibration_iff, ← trivialCofibrations_rlp]
  intro A D i hi
  exact ((parameters X).hasLiftingProperty_iff i p).mp
    (MorphismProperty.hasLiftingProperty_of_wfs _ _
      ((parameters_quillen X).map_trivialCofibration _ hi) (mem_fibrations p))

theorem mapping_kan (X Y : Cubes.{u}) [IsFibrant Y] :
    ((mapping X).obj Y).KanComplex := by
  let := (parameters X).isRightAdjoint
  exact (isFibrant_iff_of_isTerminal ((mapping X).map (terminal.from Y))
    (terminalIsTerminal.isTerminalObj (mapping X) _)).mpr (mapping_fibration _ _)

theorem constant_weak {A B : SSet.{u}} (f : A ⟶ B) [h : WeakEquivalence f] :
    WeakEquivalence (constant.map f) := (weak_iff _).mpr fun _ => h

theorem discrete_weak {X Y : Cubes.{u}} (f : X ⟶ Y) [h : WeakEquivalence f] :
    WeakEquivalence (discrete.map f) := (flat_weak f).mpr ((weak_iff f).mp h (op star))

theorem opposite_weak {X Y : Cubes.{u}} (f : X ⟶ Y) [h : WeakEquivalence f] :
    WeakEquivalence (opposite.map f) :=
  (weak_iff _).mpr fun P => (weak_iff _).mp h (reverse.op.obj P)

theorem sharp_weak {X Y : Cubes.{u}} [IsFibrant X] [IsFibrant Y]
    (f : X ⟶ Y) [WeakEquivalence f] : WeakEquivalence (sharp.map f) :=
  flat_quillen.map_fibrant_weakEquivalence _

end RSTT.Triangulated
