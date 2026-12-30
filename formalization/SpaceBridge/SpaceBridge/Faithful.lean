import SpaceBridge.Extension
import SpaceBridge.Family
import SpaceBridge.Stages
import DirectedInverse.Codes
import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations

/-! Recover a path of codes from a comparison over the zero row. -/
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

open Transfer.Double Split.External.Native

instance codeQuasi : codes.{u}.Quasicategory := Completeness.css.1.quasicategory_rowZero

theorem discreteRF (B : SSet.{u}) : IsReedyFibrant (verticallyDiscrete.obj B) := by
  intro n
  exact fibration_of_const (A := B.obj (op ⦋n⦌)) (B := (∂Δ[n] : SSet.{u}) ⟶ B)
    (matchingMap (verticallyDiscrete.obj B) n)

theorem rowExtend {E X A : BisimplicialSet.{u}} {p : E ⟶ X}
    (ha : IsReedyFibrant A) (hp : IsReedyLeftFibration p) (hx : IsSegalSpace X)
    {b : A ⟶ X} {f : rowZero.obj A ⟶ rowZero.obj E} (h : f ≫ rowZero.map p = rowZero.map b) :
    ∃ g : A ⟶ E, g ≫ p = b ∧ rowZero.map g = f := by
  let D := verticallyDiscreteAdjRowZero.{u}
  have sq : CommSq ((D.homEquiv _ _).symm f) (D.counit.app A) p b := by
    constructor
    rw [← D.homEquiv_naturality_right_symm,h]
    exact D.counit_naturality b
  have := counitLift ha hp hx
  let : sq.HasLift := this.sq_hasLift _
  refine ⟨sq.lift,sq.fac_right,?_⟩
  apply (D.homEquiv _ _).symm.injective
  exact (D.counit_naturality sq.lift).trans sq.fac_left

theorem verticalHomotopy {Γ : Double.{u+1}} {a b : Hom Γ Spaces.{u}}
    (d : Inverse.Deformation a b) :
    AreHomotopic (rowZero.map (map a)) (rowZero.map (map b)) := by
  let X := obj Spaces.{u}
  let c := (horizontalColumnFunctor 1).map (verticallyDiscreteAdjRowZero.counit.app X)
  let e (i : Fin 2) := (transposeSimplicialSpace X).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op
  have hc : categoricalEquivalences c :=
    (categoricalAnodyneExtensions_horizontalColumn_verticallyDiscreteCounit
      DirectedUniverse.fibrant 1).2
  have he : AreHomotopic (e 0) (e 1) := by
    rw [areHomotopic_iff_functionSpaceIsoClass_eq]
    apply (hc codes).injective
    rw [pre_functionSpaceIsoClass,pre_functionSpaceIsoClass]
    exact congrArg functionSpaceIsoClass ((horizontalColumn_verticallyDiscreteCounit_comp_vertex
      X (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).trans
        (horizontalColumn_verticallyDiscreteCounit_comp_vertex X
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).symm)
  let z₀ : Transfer.Arrow 1 0 := ⟨fun _ => 0,fun _ => le_rfl⟩
  let m : rowZero.obj (obj Γ) ⟶ (horizontalColumnFunctor 1).obj X := {
    app := fun _ => TypeCat.ofHom fun z =>
      d.run.app (Γ.pull (.id _) z₀ z,.id _)
    naturality := by
      intro r s k
      apply ConcreteCategory.hom_ext
      intro x
      let l := Reedy.read k.unop
      refine Eq.trans ?_ (d.run.nat l (.id 1) (Γ.pull (.id _) z₀ x,.id _))
      exact congrArg d.run.app (Prod.ext ((Γ.comp l (.id _) (.id _) z₀ x).trans
        (Γ.comp (.id _) z₀ l (.id _) x).symm) rfl) }
  have eq (i : Fin 2) : m ≫ e i =
      rowZero.map (map (d.run.comp (V.endpoint Γ i))) := by
    ext n x
    let j := Reedy.read (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
    refine (d.run.nat (.id _) j (Γ.pull (.id _) z₀ x,.id _)).symm.trans ?_
    refine congrArg d.run.app (Prod.ext ((Γ.comp (.id _) z₀ (.id _) j x).trans ?_) rfl)
    rw [show z₀.comp j = .id 0 from Transfer.Arrow.ext fun _ => (show ∀ a b : Fin 1, a = b by decide) _ _]
    exact Γ.id x
  have k := AreHomotopic.comp_left m he
  rw [eq,eq,d.start,d.finish] at k
  exact k

end
end RSTT.Simplicial.SpaceBridge
