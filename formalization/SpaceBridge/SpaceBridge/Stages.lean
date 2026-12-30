import SpaceBridge.Row
import SpaceBridge.Compare
import GroupoidAxes.Comparison
import LeanFormalizations.CompleteSegalSpaces.RelativeHorizontalRestrictionBaseChange
import LeanFormalizations.CompleteSegalSpaces.CompleteSegalPullbacks
import DirectedInverse.Vertex

/-! Detect levelwise weak equivalences using strict zero-row fibers. -/
open CategoryTheory Limits Opposite SSet MorphismProperty
open LeanFormalizations.Quasicategories LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial
open HigherToposTheory

namespace RSTT.Simplicial.SpaceBridge
open Transfer Transfer.Reedy DirectedUniverse
universe u v
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000

open RSTT.RezkComparison.GroupoidAxes
open scoped SSet.modelCategoryQuillen

theorem along {A B C D : BisimplicialSet.{u}} {f : A ⟶ B} {p : A ⟶ C}
    {q : B ⟶ D} {g : C ⟶ D} (s : IsPullback f p q g)
    (h : IsReedyLeftFibration q) : IsReedyLeftFibration p :=
  ⟨isReedyFibration_of_isPullback s h.1,fun n =>
    (monomorphisms SSet).rlp.of_isPullback
      (isPullback_relativeHorizontalRestriction_of_isPullback s _) (h.2 n)⟩

abbrev zero := (CategoryTheory.evaluation SimplexCategoryᵒᵖ SSet.{u}).obj (op ⦋0⦌)

variable {X : BisimplicialSet.{u}} {P Q : Over X}

/-- Pullback comparison along a point. The two functors evaluate
different axes and preserve the same pullback. -/
theorem onFiber (F : BisimplicialSet.{u} ⥤ SSet.{u}) [PreservesFiniteLimits F]
    (f : P ⟶ Q) {T : BisimplicialSet.{u}} (a : T ⟶ X) :
    W (F.map ((Over.pullback a).map f).left) ↔
      W ((Over.pullback (F.map a)).map ((Over.post F).map f)).left := by
  let e := PreservesPullback.iso F P.hom a
  let d := PreservesPullback.iso F Q.hom a
  let k := ((Over.pullback a).map f).left
  let l := ((Over.pullback (F.map a)).map ((Over.post F).map f)).left
  have h : F.map k ≫ d.hom = e.hom ≫ l := by
    apply pullback.hom_ext
    · have h₁ : k ≫ pullback.fst Q.hom a = pullback.fst P.hom a ≫ f.left :=
        pullback.lift_fst _ _ _
      have h₂ : l ≫ pullback.fst (F.map Q.hom) (F.map a) =
          pullback.fst (F.map P.hom) (F.map a) ≫ F.map f.left := pullback.lift_fst _ _ _
      erw [Category.assoc,Category.assoc,h₂,PreservesPullback.iso_hom_fst,
        ← Functor.map_comp,h₁,Functor.map_comp,PreservesPullback.iso_hom_fst_assoc]
    · have h₁ : k ≫ pullback.snd Q.hom a = pullback.snd P.hom a := pullback.lift_snd _ _ _
      have h₂ : l ≫ pullback.snd (F.map Q.hom) (F.map a) =
          pullback.snd (F.map P.hom) (F.map a) := pullback.lift_snd _ _ _
      erw [Category.assoc,Category.assoc,h₂,PreservesPullback.iso_hom_snd,
        ← Functor.map_comp,h₁,PreservesPullback.iso_hom_snd]
  unfold W
  erw [← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ d.hom,
    h,simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]

abbrev unit := (CategoryTheory.Functor.const SimplexCategoryᵒᵖ).obj (Δ[0] : SSet.{u})

def terminalUnit : IsTerminal unit.{u} :=
  SSet.stdSimplex.isTerminalObj₀.isTerminalObj (CategoryTheory.Functor.const _) _

def basePoint (v : Δ[0] ⟶ zero.obj X) : unit ⟶ X where
  app i := v ≫ X.map (SimplexCategory.isTerminalZero.from i.unop).op
  naturality _ _ f := by
    change 𝟙 _ ≫ _ = _
    rw [Category.id_comp,Category.assoc,← Functor.map_comp]
    exact congrArg (fun k => v ≫ X.map k) (Quiver.Hom.unop_inj
      (SimplexCategory.isTerminalZero.hom_ext _ _))

theorem basePoint_zero (v : Δ[0] ⟶ zero.obj X) : zero.map (basePoint v) = v := by
  change v ≫ X.map (SimplexCategory.isTerminalZero.from ⦋0⦌).op = v
  rw [show SimplexCategory.isTerminalZero.from ⦋0⦌ = 𝟙 _ from
    SimplexCategory.isTerminalZero.hom_ext _ _,op_id,X.map_id]
  exact Category.comp_id _

theorem atPoint (hp : IsReedyLeftFibration P.hom) (a : unit ⟶ X) :
    GroupoidalCSS ((Over.pullback a).obj P).left := by
  apply criterion.mpr
  let e := terminalUnit.uniqueUpToIso terminalIsTerminal
  exact along (f := pullback.fst P.hom a) (g := e.inv ≫ a) ((IsPullback.of_hasPullback P.hom a).of_iso (Iso.refl _) (Iso.refl _) e
    (Iso.refl _) (by simp) (terminalIsTerminal.hom_ext _ _) (by simp)
      (show a ≫ 𝟙 _ = e.hom ≫ e.inv ≫ a by rw [Iso.hom_inv_id_assoc,Category.comp_id])) hp

theorem zeroLeft (hp : IsReedyFibration P.hom) : leftFibrations (zero.map P.hom) := by
  let a := horizontalWeightedLimitMap P.hom ∂Δ[0]
  let b := matchingMap X 0
  have : IsIso a := isIso_of_isTerminal (matchingObjectZeroTerminal P.left)
    (matchingObjectZeroTerminal X) a
  have h : HomotopicalAlgebra.fibrations SSet (relativeMatchingMap P.hom 0) :=
    (SSet.modelCategoryQuillen.fibration_iff _).mp (hp 0)
  rw [kanFibrations_eq_left_inf_right] at h
  have e : zero.map P.hom = relativeMatchingMap P.hom 0 ≫ pullback.snd a b :=
    (pullback.lift_snd _ _ _).symm
  rw [e]
  exact leftFibrations.comp_mem _ _ h.1 (leftFibrations.of_isIso _)

theorem zeroUniversal (hp : IsReedyLeftFibration P.hom) (hq : IsReedyLeftFibration Q.hom)
    (f : P ⟶ Q) (hf : Universal ((Over.post rowZero).map f)) :
    Universal ((Over.post zero).map f) := by
  let _ : PreservesLimits rowZero.{u} := verticallyDiscreteAdjRowZero.rightAdjoint_preservesLimits
  have h (v : Δ[0] ⟶ zero.obj X) : W ((Over.pullback v).map ((Over.post zero).map f)).left := by
    let a := basePoint v
    let g := ((Over.pullback a).map f).left
    have r := (onFiber rowZero f a).mpr (hf _)
    have k := (levelwise_iff (atPoint hp a) (atPoint hq a) g).mpr r (op ⦋0⦌)
    exact (basePoint_zero v) ▸ (onFiber zero f a).mp k
  have u₁ := zeroLeft hp.1
  have u₂ := zeroLeft hq.1
  have hh := (covariantHEquivalences_iff_geometric_vertexFibres
    ((Over.post zero).map f) u₁ u₂).mpr h
  exact fun {_} t => simplicialGeometricWeakEquivalences_pullback_of_covariantHEquivalences
    _ u₁ u₂ hh t

open HomotopicalAlgebra

local instance model : ModelCategory SSet.{u} := kanQuillenModelCategory

/-- The initial data for a lift of an n-simplex form a pullback of the
zero-th level along the initial vertex restriction. -/
theorem initialSquare (P : Over X) (n : ℕ) :
    let i := horizontalInitialVertex.{u} n
    let a := horizontalWeightedLimitMap P.hom Δ[0]
    let t := horizontalRestriction X i
    IsPullback (pullback.fst a t ≫ (horizontalWeightedLimitStdSimplex P.left 0).hom)
      (pullback.snd a t) (zero.map P.hom) (t ≫ (horizontalWeightedLimitStdSimplex X 0).hom) :=
  let i := horizontalInitialVertex.{u} n
  let a := horizontalWeightedLimitMap P.hom Δ[0]
  let t := horizontalRestriction X i
  (IsPullback.of_hasPullback a t).paste_horiz
    (IsPullback.of_horiz_isIso (fst := (horizontalWeightedLimitStdSimplex P.left 0).hom)
      (snd := a) (g := (horizontalWeightedLimitStdSimplex X 0).hom) (f := zero.map P.hom)
      ⟨(horizontalWeightedLimitStdSimplex_natural P.hom 0).symm⟩)

theorem level (f : P ⟶ Q) (hp : IsReedyLeftFibration P.hom) (hq : IsReedyLeftFibration Q.hom)
    (hf : Universal ((Over.post zero).map f)) (n : ℕ) : W (f.left.app (op ⦋n⦌)) := by
  let i := horizontalInitialVertex.{u} n
  let k := horizontalWeightedLimitMap f.left Δ[0]
  have w (K : SSet.{u}) : horizontalWeightedLimitMap P.hom K =
      horizontalWeightedLimitMap f.left K ≫ horizontalWeightedLimitMap Q.hom K := by
    rw [← f.w]
    exact (horizontalWeightedLimitFunctor K).map_comp f.left Q.hom
  let t := pullback.map (horizontalWeightedLimitMap P.hom Δ[0]) (horizontalRestriction X i)
    (horizontalWeightedLimitMap Q.hom Δ[0]) (horizontalRestriction X i)
    k (𝟙 _) (𝟙 _) (by rw [Category.comp_id]; exact w _) (by simp)
  let b := horizontalRestriction X i ≫ (horizontalWeightedLimitStdSimplex X 0).hom
  let u₁ := ((Over.pullback b).map ((Over.post zero).map f)).left
  have eq : t ≫ (initialSquare Q n).isoPullback.hom =
      (initialSquare P n).isoPullback.hom ≫ u₁ := by
    apply pullback.hom_ext
    · have e : u₁ ≫ pullback.fst (zero.map Q.hom) b =
          pullback.fst (zero.map P.hom) b ≫ zero.map f.left := pullback.lift_fst _ _ _
      erw [Category.assoc,Category.assoc,e,(initialSquare Q n).isoPullback_hom_fst,
        (initialSquare P n).isoPullback_hom_fst_assoc]
      simp [t,i,k,horizontalWeightedLimitStdSimplex_natural,zero]
    · have e : u₁ ≫ pullback.snd (zero.map Q.hom) b =
          pullback.snd (zero.map P.hom) b := pullback.lift_snd _ _ _
      erw [Category.assoc,Category.assoc,e,(initialSquare Q n).isoPullback_hom_snd,
        (initialSquare P n).isoPullback_hom_snd]
      simp [t,i]
  have ht : WeakEquivalence t := by
    rw [weakEquivalence_iff]
    change simplicialGeometricWeakEquivalences t
    erw [← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _
      (initialSquare Q n).isoPullback.hom,eq,
      simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]
    exact hf b
  have hr : horizontalWeightedLimitMap f.left Δ[n] ≫ relativeHorizontalRestriction Q.hom i =
      relativeHorizontalRestriction P.hom i ≫ t := by
    apply pullback.hom_ext
    · simp [t]
      exact (horizontalRestrictionNatTrans i).naturality f.left
    · simp [t]
      exact (w _).symm
  have hu := Inverse.initial_weak hp n
  have hv := Inverse.initial_weak hq n
  have hg : WeakEquivalence (horizontalWeightedLimitMap f.left Δ[n]) :=
    weakEquivalence_of_postcomp_of_fac hr
  exact (weakEquivalence_iff _).mp
    (weakEquivalence_of_precomp_of_fac (horizontalWeightedLimitStdSimplex_natural f.left n).symm)

end
end RSTT.Simplicial.SpaceBridge
