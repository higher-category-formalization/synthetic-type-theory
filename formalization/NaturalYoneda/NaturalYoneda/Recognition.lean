import TwistedHCFP.Laws
import HigherToposTheory.Chapter2.CovariantSimplicialModel
import HigherToposTheory.Chapter4.PointedYonedaTriangles
import HigherToposTheory.Chapter4.ClassifiedLeftFibrationColimits
import LeanFormalizations.Quasicategories.PointUndercategoryEquivalence

/-!
# Corepresentation by transport of an element

Lift the tautological cylinder of fixed-source arrows, **once** for all
targets. To recognize the resulting map of left fibrations, one may compute
its action on right mapping spaces using any other choice of lifts.
-/

open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories HigherToposTheory
open scoped Simplicial
namespace RSTT.Corepresentation
open TwistedTransfer.Laws
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 4500

variable {X C E : SSet.{u}}

/-- Universal cylinder, using a right-hand interval. -/
def path (x : X _⦋0⦌) : fixedSourceArrows x ⊗ Δ[1] ⟶ X :=
  (β_ _ _).hom ≫ (fixedSourceArrowsHomEquiv x (𝟙 _)).val

theorem path_zero (x : X _⦋0⦌) : SSet.ι₀ ≫ path x = SSet.const x := by
  rw [path, ← Category.assoc, ι₀_braiding_eq_leftCylinderEndpoint]
  exact (fixedSourceArrowsHomEquiv x (𝟙 _)).property

theorem path_one (x : X _⦋0⦌) : SSet.ι₁ ≫ path x = fixedSourceArrowsTarget x := by
  rw [path, ← Category.assoc, ι₁_braiding_eq_leftCylinderEndpoint,
    fixedSourceArrowsHomEquiv_target, Category.id_comp]

theorem path_probe {T : SSet.{u}} {x y : X _⦋0⦌} (a : T ⟶ cylinderMappingFiber x y) :
    (a ≫ cylinderToFixedSource x y) ▷ Δ[1] ≫ path x = cylinderFamilyPrism a := by
  rw [path, cylinderFamilyPrism, ← Category.assoc, BraidedCategory.braiding_naturality_left,
    Category.assoc, ← fixedSourceArrowsHomEquiv_naturality, Category.comp_id,
    cylinderToFixedSource_probe]

variable {p : E ⟶ C} {r : X ⟶ C} {x : X _⦋0⦌} {e : (Δ[0] : SSet.{u}) ⟶ E}

abbrev startAt {T : SSet.{u}} (e : (Δ[0] : SSet.{u}) ⟶ E) : T ⟶ E :=
  SSet.stdSimplex.isTerminalObj₀.from T ≫ e

/-- A comparison over the base with its transport witness. -/
structure Match (p : E ⟶ C) (r : X ⟶ C) (x : X _⦋0⦌) (e : (Δ[0] : SSet.{u}) ⟶ E) where
  map : Over.mk (fixedSourceArrowsTarget x) ⟶ Over.mk (pullback.snd p r)
  transport : Motion p (path x ≫ r) (startAt e) (map.left ≫ pullback.fst p r)

theorem exists_match (hp : leftFibrations p) (he : e ≫ p = SSet.const x ≫ r) :
    Nonempty (Match p r x e) := by
  have sq : CommSq (startAt e) SSet.ι₀ p (path x ≫ r) := ⟨by
    rw [startAt, Category.assoc, he, ← Category.assoc, SSet.comp_const,
      ← Category.assoc, path_zero]⟩
  obtain ⟨l⟩ := ((leftAnodyneExtensions_initialCylinderEndpoint _ p hp).sq_hasLift sq).exists_lift
  have w : (SSet.ι₁ ≫ l.l) ≫ p = fixedSourceArrowsTarget x ≫ r := by
    rw [Category.assoc, l.fac_right, ← Category.assoc, path_one]
  refine ⟨⟨Over.homMk (pullback.lift _ _ w) (pullback.lift_snd _ _ _),
    l.l, l.fac_right, l.fac_left, ?_⟩⟩
  exact (pullback.lift_fst _ _ w).symm

/-- Independent lifts with the same start give homotopic maps into
the strict fiber, including all the simplicial parameters. -/
theorem unique {T : SSet.{u}} (hp : leftFibrations p) {b : T ⊗ Δ[1] ⟶ C}
    {i : T ⟶ E} {v : C _⦋0⦌} {f g : T ⟶ pullback p (SSet.const (X := Δ[0]) v)}
    (a : Motion p b i (f ≫ pullback.fst _ _)) (d : Motion p b i (g ≫ pullback.fst _ _)) :
    Nonempty (SSet.Homotopy f g) := by
  let D := (Δ[0] : SSet.{u})
  let r : D ⟶ C := SSet.const v
  let read {Z : SSet.{u}} : Z ⟶ D ⊗ Z := lift (SSet.stdSimplex.isTerminalObj₀.from Z) (𝟙 Z)
  let m := (sectionSpaceHomEquiv p r _ (𝟙 _)).val
  let ev : sectionSpace p r ⟶ pullback p r :=
    pullback.lift (read ≫ m) (SSet.stdSimplex.isTerminalObj₀.from _)
      (by rw [Category.assoc, show m ≫ p = fst _ _ ≫ r from
        (sectionSpaceHomEquiv p r _ (𝟙 _)).property, ← Category.assoc, lift_fst])
  let sec (q : T ⟶ pullback p r) := (sectionSpaceHomEquiv p r T).symm
    ⟨snd _ _ ≫ q ≫ pullback.fst _ _, by
      rw [Category.assoc, Category.assoc, pullback.condition]
      simp only [r, SSet.comp_const]⟩
  have es (q : T ⟶ pullback p r) : sec q ≫ ev = q := by
    apply pullback.hom_ext
    · have h : sec q ≫ read = read ≫ D ◁ sec q := by
        apply CartesianMonoidalCategory.hom_ext
        · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
        · simp [read]
      rw [Category.assoc, pullback.lift_fst, ← Category.assoc, h, Category.assoc]
      have hm := sectionSpaceHomEquiv_comp_parameter p r (𝟙 _) (sec q)
      rw [Category.comp_id] at hm
      change _ = _ ≫ m at hm
      rw [← hm]
      simp only [sec, Equiv.apply_symm_apply, read, lift_snd_assoc, Category.id_comp]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have s (q : T ⟶ pullback p r) (a : Motion p b i (q ≫ pullback.fst _ _)) :
      Motion p ((snd D T) ▷ Δ[1] ≫ b) (snd D T ≫ i) (sectionSpaceHomEquiv p r _ (sec q)).val := by
    simp only [sec, Equiv.apply_symm_apply]
    exact TwistedTransfer.Laws.change (snd D T) a
  obtain ⟨H⟩ := TwistedTransfer.Laws.unique hp (s f a) (s g d)
  have HH : Nonempty (SSet.Homotopy (sec f ≫ ev) (sec g ≫ ev)) :=
    ⟨SSet.RelativeMorphism.Homotopy.postcomp H (SSet.RelativeMorphism.botEquiv.symm ev)
      (SSet.Subcomplex.isInitialBot.hom_ext _ _)⟩
  rwa [es, es] at HH

namespace Match
variable (M : Match p r x e) (y : X _⦋0⦌) {v : C _⦋0⦌}
  (hy : (SSet.const (X := Δ[0]) y) ≫ r = SSet.const v)

abbrev inclusion :=
  rightMappingSpaceCylinderInclusion x y ≫ (fixedSourceTargetFiberIso x y).inv

abbrev forgetBase :=
  (pullbackLeftPullbackSndIso p r (SSet.const (X := Δ[0]) y)).hom ≫
    eqToHom (congrArg (fun d : (Δ[0] : SSet.{u}) ⟶ C => pullback p d) hy)

def component : HigherToposTheory.rightMappingSpace x y ⟶ pullback p (SSet.const (X := Δ[0]) v) :=
  inclusion (x := x) y ≫ ((Over.pullback (SSet.const (X := Δ[0]) y)).map M.map).left ≫
    forgetBase (p := p) y hy

private theorem cast_fst {d d' : (Δ[0] : SSet.{u}) ⟶ C} (h : d = d') :
    eqToHom (congrArg (fun d : (Δ[0] : SSet.{u}) ⟶ C => pullback p d) h) ≫ pullback.fst p d' = pullback.fst p d := by
  subst d'
  simp

theorem component_motion :
    Motion p (cylinderFamilyPrism (rightMappingSpaceCylinderInclusion x y) ≫ r) (startAt e)
      (M.component y hy ≫ pullback.fst _ _) := by
  let k := rightMappingSpaceCylinderInclusion x y ≫ cylinderToFixedSource x y
  have h := TwistedTransfer.Laws.change k M.transport
  have h₀ : k ≫ startAt e = startAt e := by
    rw [startAt, ← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext
      (k ≫ SSet.stdSimplex.isTerminalObj₀.from _) (SSet.stdSimplex.isTerminalObj₀.from _)]
  rw [h₀, ← Category.assoc, show k ▷ Δ[1] ≫ path x = _ from path_probe _] at h
  have hm : ((Over.pullback (SSet.const (X := Δ[0]) y)).map M.map).left ≫
      pullback.fst (pullback.snd p r) (SSet.const (X := Δ[0]) y) =
      pullback.fst (fixedSourceArrowsTarget x) (SSet.const (X := Δ[0]) y) ≫ M.map.left :=
    pullback.lift_fst _ _ _
  rw [component, forgetBase, Category.assoc, Category.assoc, Category.assoc, Category.assoc, cast_fst hy,
    pullbackLeftPullbackSndIso_hom_fst, reassoc_of% hm]
  simpa only [inclusion, k, cylinderToFixedSource, Category.assoc] using h

theorem agrees (hp : leftFibrations p)
    {f : HigherToposTheory.rightMappingSpace x y ⟶ pullback p (SSet.const (X := Δ[0]) v)}
    (a : Motion p (cylinderFamilyPrism (rightMappingSpaceCylinderInclusion x y) ≫ r)
      (startAt e) (f ≫ pullback.fst _ _)) :
    Nonempty (SSet.Homotopy (M.component y hy) f) :=
  Corepresentation.unique hp (M.component_motion y hy) a

include hy in
theorem weak [X.Quasicategory] (hp : leftFibrations p)
    {f : HigherToposTheory.rightMappingSpace x y ⟶ pullback p (SSet.const (X := Δ[0]) v)}
    (a : Motion p (cylinderFamilyPrism (rightMappingSpaceCylinderInclusion x y) ≫ r)
      (startAt e) (f ≫ pullback.fst _ _)) (hf : simplicialGeometricWeakEquivalences f) :
    simplicialGeometricWeakEquivalences
      ((Over.pullback (SSet.const (X := Δ[0]) y)).map M.map).left := by
  have h : simplicialGeometricWeakEquivalences (M.component y hy) :=
    Simplicial.DiagramTransport.homotopic_weak (M.agrees y hy hp a) hf
  have hw : simplicialGeometricWeakEquivalences (inclusion (x := x) y) :=
    simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences_of_homotopyInverse
        (hasSimplicialHomotopyInverse_rightMappingSpaceCylinderInclusion _ _))
      (simplicialGeometricWeakEquivalences.of_isIso _)
  have ht : simplicialGeometricWeakEquivalences (forgetBase (p := p) y hy) := by
    unfold forgetBase
    exact simplicialGeometricWeakEquivalences.of_isIso _
  exact simplicialGeometricWeakEquivalences.of_postcomp _ _ ht
    (simplicialGeometricWeakEquivalences.of_precomp _ _ hw h)

end Match

theorem under [X.Quasicategory] (x : X _⦋0⦌) :
    LeftFibrationCovariantZigzag
      (Over.mk (simplicialUndercategoryProjection (SSet.const (X := Δ[0]) x)))
      (Over.mk (fixedSourceArrowsTarget x)) := by
  have hp := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection (SSet.const (X := Δ[0]) x))
  have hq := leftFibrations_fixedSourceArrowsTarget x
  refine Relation.EqvGen.rel _ _ ⟨hp, hq,
    Over.homMk (undercategoryToFixedSource (p := SSet.const x) (a := x) rfl)
      (undercategoryToFixedSource_projection rfl),
    covariantHEquivalences_of_sliceUnderlyingCategoricalEquivalence _ ?_⟩
  exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
    (categoricalEquivalences_pointUndercategoryToFixedSourceArrows x)

end
end RSTT.Corepresentation
