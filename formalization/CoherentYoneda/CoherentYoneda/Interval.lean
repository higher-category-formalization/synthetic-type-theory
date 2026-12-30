import CoherentYoneda.Embedding

/-! A common mapping space from the equivalence between the two diagrams. -/
open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial

namespace RSTT.YonedaBridge
open Simplicial.SpaceBridge
open Simplicial.Split Simplicial.Split.Representable
noncomputable section
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
open MonoidalClosed CartesianMonoidalCategory SSet.coherentIso
namespace Interval
abbrev J := SSet.coherentIso.{u}

theorem kan : J.{u}.KanComplex :=
  (leftFibrations_terminal_iff_kanComplex _).mp (by
    rintro _ _ i ⟨a,_⟩
    exact rlp_terminal_from _ inferInstance)

theorem pi : (monomorphisms SSet).rlp (SSet.stdSimplex.isTerminalObj₀.from J.{u}) := by
  let t := SSet.stdSimplex.isTerminalObj₀.{u}
  rw [show t.from J = terminal.from J ≫
    (terminalIsTerminal.uniqueUpToIso t).hom by exact t.hom_ext _ _]
  exact (monomorphisms SSet).rlp.comp_mem _ _ rlp_terminal_from
    ((monomorphisms SSet).rlp.of_isIso _)

theorem distinct : (x₀.{u} : J _⦋0⦌) ≠ x₁ := by
  intro h
  have e := congrArg (fun z : J.{u} _⦋0⦌ => z.obj 0) h
  cases e

variable (Y : SSet.{u}) [Y.Quasicategory]
def into (K : SSet.{u}) := curry (snd K Y)

omit [Y.Quasicategory] in
theorem isoPoint : IsIso (into Y (Δ[0] : SSet.{u})) := by
  let k := SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)
  refine ⟨evalAtVertex k Y,?_,?_⟩
  · rw [comp_evalAtVertex,into,uncurry_curry,lift_snd]
  · apply uncurry_injective
    rw [into,← curry_natural_left,uncurry_curry]
    rw [whiskerLeft_snd]
    have q := comp_evalAtVertex (X := Y) k (𝟙 _)
    rw [Category.id_comp] at q
    rw [q,← Category.assoc]
    have s : lift (SSet.const k) (snd (Δ[0] : SSet.{u}) ((ihom Δ[0]).obj Y)) = 𝟙 _ := by
      apply CartesianMonoidalCategory.hom_ext
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      · rw [lift_snd,Category.id_comp]
    rw [← Category.id_comp (uncurry (𝟙 _))]
    refine congrArg (· ≫ _) (Eq.trans ?_ s)
    apply CartesianMonoidalCategory.hom_ext
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [Category.assoc,lift_snd,lift_snd,Category.comp_id]

theorem evalEquivalence (i : J.{u} _⦋0⦌) :
    SSet.categoricalEquivalences (evalAtVertex i Y) := by
  let := kan.{u}
  let e := SSet.stdSimplex.isTerminalObj₀.{u}.from J
  let : (Δ[0] : SSet.{u}).KanComplex := by
    apply (leftFibrations_terminal_iff_kanComplex _).mp
    let := isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀.{u} terminalIsTerminal
      (terminal.from (Δ[0] : SSet.{u}))
    exact leftFibrations.of_isIso _
  have r : SSet.categoricalEquivalences e :=
    (SSet.categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan e).mpr
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ pi)
  have t : into Y Δ[0] ≫ (pre e).app Y = into Y J := by
    apply uncurry_injective
    rw [into,into,uncurry_pre_app,uncurry_curry,uncurry_curry,whiskerRight_snd]
  let := isoPoint Y
  have k : SSet.categoricalEquivalences (into Y J) := by
    rw [← t]
    exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
      ((SSet.categoricalEquivalences_iff_pre e).mp r Y)
  apply SSet.categoricalEquivalences.of_precomp _ _ k
  rw [comp_evalAtVertex,into,uncurry_curry,lift_snd]
  exact SSet.categoricalEquivalences.id_mem _

variable {X : SSet.{u}} {Y} {f g : X ⟶ Y}

/-- The two maps are obtained by postcomposition with categorical
equivalences from one common diagram. -/
theorem common (h : AreHomotopic f g) :
    ∃ F : X ⟶ (ihom J).obj Y, F ≫ evalAtVertex x₀ Y = f ∧ F ≫ evalAtVertex x₁ Y = g := by
  let := kan.{u}
  have c : HigherToposTheory.IsWeaklyContractible J.{u} := geometric_of_rlp pi
  obtain ⟨H,r,s⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom c distinct f g).mp h
  refine ⟨curry ((β_ J X).hom ≫ H),?_,?_⟩
  · rw [comp_evalAtVertex,uncurry_curry,← Category.assoc]
    exact Eq.trans (congrArg (· ≫ H) (by apply CartesianMonoidalCategory.hom_ext <;> simp)) r
  · rw [comp_evalAtVertex,uncurry_curry,← Category.assoc]
    exact Eq.trans (congrArg (· ≫ H) (by apply CartesianMonoidalCategory.hom_ext <;> simp)) s
end Interval

end
end RSTT.YonedaBridge
