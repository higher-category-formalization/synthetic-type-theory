import DiagramTransport.Function
import DiagramTransport.Parameter

/-! The arrow-to-function map on simplicial sections, with fixed endpoints. -/
open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial
namespace RSTT.Simplicial.DiagramTransport
open SpaceBridge Transfer Transfer.Reedy DirectedUniverse
open Transfer.Double Families Split
noncomputable section
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4500
open SpaceBridge.Transport
namespace Real
variable {B : SSet.{u+1}} (a b : Hom (context B) Spaces.{u})

def contextIso (B : SSet.{u+1}) : obj (context B) ≅ verticallyDiscrete.obj B := by
  refine NatIso.ofComponents (fun m => ?_) ?_
  · refine NatIso.ofComponents (fun n => Iso.refl (B.obj m)) ?_
    intro i j f
    ext x
    exact ConcreteCategory.congr_hom (B.map_id m) x
  · intro i j f
    ext n x
    exact congrArg (fun k => B.map k x) (write_read f)

theorem fibrant : IsReedyFibrant (bundle a) := by
  apply isReedyFibrant_of_isReedyFibration (f := map (Inverse.proj a))
  · apply (hornTest _).mp
    apply (Families.Universe.horns_iff _).mp
    exact fun i => Inverse.pass a (.inl i)
  exact isReedyFibrant_of_isReedyFibration (isReedyFibration_of_isIso (contextIso B).hom) (discreteRF _)

theorem restrict_triv : (monomorphisms SSet).rlp (restrict a b) := by
  intro K L j hj
  have : Mono j := hj
  constructor
  intro s t sq
  let y := CartesianMonoidalCategory.fst (bundle a) (discrete.obj L) ≫ dest a b
  have e : rowZero.obj (bundle a) ◁ j ≫ Sections.run t = rowZero.map (act a b s) := by
    rw [← Sections.pre,← sq.w,apply_restrict]
  obtain ⟨k,hk,hj',ht⟩ := extend (j := j) (fibrant a) generic_left Completeness.css.1
    (act a b s) y (Sections.run t)
    (by rw [show act a b s ≫ map pointed = _ from unpack_over a b _ (ends a b s)]
        unfold y
        rw [CartesianMonoidalCategory.whiskerLeft_fst_assoc])
    (Sections.over t) e
  obtain ⟨l,hl⟩ := act_surj a b k hk
  refine ⟨⟨⟨l,act_inj a b ?_,Sections.ext ?_⟩⟩⟩
  · rw [act_pre,hl,hj']
  · rw [apply_restrict,hl,ht]

abbrev arrows := sectionSpace (rowZero.map (map Action.endpoints)) (target a b)

def motion : arrows a b ⟶ sections a b :=
  Sections.post (target a b) (rowZero.map (map Action.comparison))
    (q := rowZero.map (map funEnds)) rfl ≫ restrict a b

theorem motion_weak : W (motion a b) := by
  have hu := Sections.brown (a := map Action.endpoints) (b := map funEnds)
    (f := map Action.comparison) Action.arrow_fib
    (pull_fibration _ _ UniverseExtension.Maps.endpoints_fib)
    Inverse.directed_univalence rfl (target a b)
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ hu (Sections.weak (restrict_triv a b))

end Real

end
end RSTT.Simplicial.DiagramTransport
