import RezkComparison.Discrete
import YonedaBridge.Axes
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# The two axes of a groupoidal complete Segal space

Compare the geometric §10.10 criterion with the left fibration condition
over a point. This gives a natural zigzag through the bisimplicial
diagonal. No fibrancy assumption on the diagonal enters the argument.
-/

open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory HigherToposTheory.WeakExponentialLimit.Dugger
open RSTT.RezkComparison RSTT.Simplicial.Transfer.Reedy RSTT.YonedaBridge
open scoped Simplicial SSet.modelCategoryQuillen

namespace RSTT.RezkComparison.GroupoidAxes
noncomputable section
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option maxRecDepth 4096
variable {X Y : BisimplicialSet.{u}}

def GroupoidalCSS (X : BisimplicialSet.{u}) : Prop :=
  IsCompleteSegalSpaceSpec X ∧ IsGroupoid (rowZero.obj X).HomotopyCategory

theorem left_iff_discrete (h : IsReedyFibrant X) :
    IsReedyLeftFibration (terminal.from X) ↔ Groupoidal.DiscreteTest X :=
  left_iff ((isReedyFibration_iff_isReedyFibrant_of_isTerminal
    terminalIsTerminal (terminal.from X)).mpr h)
    (Functor.PullbackObjObj.ofIsTerminal MonoidalClosed.internalHom
      (verticallyDiscrete.map endpoint) (terminal.from X) terminalIsTerminal)

/-- The map to a point is a Reedy left fibration exactly for groupoidal CSS.
The converse obtains Reedy fibrancy from the terminal map. -/
theorem criterion : GroupoidalCSS X ↔ IsReedyLeftFibration (terminal.from X) := by
  constructor
  · intro h
    have r := h.1.1.1
    exact (left_iff_discrete r).mpr ((Groupoidal.theorem1010 r).mpr h)
  · intro h
    have r := (isReedyFibration_iff_isReedyFibrant_of_isTerminal terminalIsTerminal (terminal.from X)).mp h.1
    exact (Groupoidal.theorem1010 r).mp ((left_iff_discrete r).mp h)

theorem verticalKan (h : GroupoidalCSS X) : (Axes.objects X).KanComplex :=
  h.1.1.1.kanComplex_objZero

theorem horizontalKan (h : GroupoidalCSS X) : (rowZero.obj X).KanComplex :=
  Groupoidal.rowKan h.1.1.1 ((Groupoidal.theorem1010 h.1.1.1).mpr h)

theorem vertical (h : GroupoidalCSS X) :
    simplicialGeometricWeakEquivalences (Axes.vertical X) :=
  Axes.vertical_weak (criterion.mp h)

theorem horizontal (h : GroupoidalCSS X) :
    simplicialGeometricWeakEquivalences (Axes.horizontal X) :=
  Axes.horizontal_weak h.1.1.1

local notation "K" => toKanHomotopyCategory
local notation "W" => simplicialGeometricWeakEquivalences

/-- A right inverse to a weak equivalence is a weak equivalence. -/
theorem rightInverse {A B : SSet.{u}} {i : A ⟶ B} {p : B ⟶ A} (w : W p)
    (e : i ≫ p = 𝟙 _) : W i := by
  let : IsIso (toKanHomotopyCategory.map p) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map p).mp w
  have : IsIso (toKanHomotopyCategory.map i ≫ toKanHomotopyCategory.map p) := by
    rw [← Functor.map_comp,e,CategoryTheory.Functor.map_id]
    infer_instance
  exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map i).mpr
    (IsIso.of_isIso_comp_right (toKanHomotopyCategory.map i) (toKanHomotopyCategory.map p))

/-- Weak equivalences compare strictly along commuting squares with two weak sides. -/
theorem square {A B C D : SSet.{u}} {f : A ⟶ B} {g : C ⟶ D}
    {i : A ⟶ C} {j : B ⟶ D} (e : i ≫ g = f ≫ j) (hi : W i) (hj : W j) :
    W f ↔ W g := by
  let : IsIso (toKanHomotopyCategory.map i) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map i).mp hi
  let : IsIso (toKanHomotopyCategory.map j) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map j).mp hj
  have h : toKanHomotopyCategory.map i ≫ toKanHomotopyCategory.map g =
      toKanHomotopyCategory.map f ≫ toKanHomotopyCategory.map j := by
    rw [← Functor.map_comp,← Functor.map_comp,e]
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
    simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
  constructor
  · intro hf
    have : IsIso (toKanHomotopyCategory.map i ≫ toKanHomotopyCategory.map g) := by rw [h]; infer_instance
    exact IsIso.of_isIso_comp_left (toKanHomotopyCategory.map i) (toKanHomotopyCategory.map g)
  · intro hg
    have : IsIso (toKanHomotopyCategory.map f ≫ toKanHomotopyCategory.map j) := by rw [← h]; infer_instance
    exact IsIso.of_isIso_comp_right (toKanHomotopyCategory.map f) (toKanHomotopyCategory.map j)

/-- The common augmentation from the object space is levelwise a weak equivalence. -/
theorem level (h : GroupoidalCSS X) (d : SimplexCategoryᵒᵖ) :
    W (X.map (Axes.drop d)) := by
  rcases d with ⟨⟨n⟩⟩
  have p := Axes.horizontalFirst (criterion.mp h) n
  have r : W (X.map (Axes.first n)) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ p)
  apply rightInverse r
  rw [← Functor.map_comp,Axes.retract,CategoryTheory.Functor.map_id]

theorem changeLevel (h : GroupoidalCSS X) {d e : SimplexCategoryᵒᵖ} (θ : d ⟶ e) :
    W (X.map θ) := by
  have a : X.map (Axes.drop d) ≫ X.map θ = 𝟙 _ ≫ X.map (Axes.drop e) := by
    rw [Category.id_comp,← Functor.map_comp]
    exact congrArg X.map (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
  exact (square a (level h d) (level h e)).mp (simplicialGeometricWeakEquivalences.id_mem _)

theorem vertical_iff (hx : GroupoidalCSS X) (hy : GroupoidalCSS Y) (f : X ⟶ Y) :
    W (f.app (op ⦋0⦌)) ↔ W (bisimplicialDiagonal.map f) :=
  square (Axes.vertical_natural f) (vertical hx) (vertical hy)

theorem horizontal_iff (hx : IsReedyFibrant X) (hy : IsReedyFibrant Y) (f : X ⟶ Y) :
    W (rowZero.map f) ↔ W (bisimplicialDiagonal.map f) :=
  square (Axes.horizontal_natural f) (Axes.horizontal_weak hx) (Axes.horizontal_weak hy)

/-- On groupoidal complete Segal spaces one row detects all levelwise weak equivalences. -/
theorem levelwise_iff (hx : GroupoidalCSS X) (hy : GroupoidalCSS Y) (f : X ⟶ Y) :
    (∀ d, W (f.app d)) ↔ W (rowZero.map f) := by
  rw [horizontal_iff hx.1.1.1 hy.1.1.1,← vertical_iff hx hy]
  exact ⟨fun h => h _,fun h d =>
    (square (f.naturality (Axes.drop d)) (level hx d) (level hy d)).mp h⟩

abbrev columnZero := (CategoryTheory.evaluation SimplexCategoryᵒᵖ SSet.{u}).obj (op ⦋0⦌)

/-- The two legs are natural before localization. -/
def columnToDiagonal : columnZero.{u} ⟶ bisimplicialDiagonal.{u} where
  app := Axes.vertical
  naturality _ _ f := (Axes.vertical_natural f).symm

def rowToDiagonal : rowZero.{u} ⟶ bisimplicialDiagonal.{u} where
  app := Axes.horizontal
  naturality _ _ f := (Axes.horizontal_natural f).symm

section
variable {I : Type v} [Category.{w} I] (D : I ⥤ BisimplicialSet.{u})
    (h : ∀ i, GroupoidalCSS (D.obj i))

def columnIso : D ⋙ columnZero ⋙ K ≅ D ⋙ bisimplicialDiagonal ⋙ K :=
  let α := Functor.whiskerLeft D (Functor.whiskerRight columnToDiagonal K)
  NatIso.ofComponents (fun i =>
    let _ : IsIso (α.app i) :=
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).mp (vertical (h i))
    asIso (α.app i)) (fun {_ _} f => α.naturality f)

def rowIso : D ⋙ rowZero ⋙ K ≅ D ⋙ bisimplicialDiagonal ⋙ K :=
  let α := Functor.whiskerLeft D (Functor.whiskerRight rowToDiagonal K)
  NatIso.ofComponents (fun i =>
    let _ : IsIso (α.app i) :=
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).mp (horizontal (h i))
    asIso (α.app i)) (fun {_ _} f => α.naturality f)

/-- Any diagram of groupoidal CSS has canonically isomorphic diagrams of spaces. -/
def axes : D ⋙ columnZero ⋙ K ≅ D ⋙ rowZero ⋙ K :=
  columnIso D h ≪≫ (rowIso D h).symm

end
end
end RSTT.RezkComparison.GroupoidAxes
