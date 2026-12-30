import RezkComparison.Triangles
import LeanFormalizations.Quasicategories.FirstOuterHornFilling
import LeanFormalizations.Quasicategories.LastOuterHornFilling
import LeanFormalizations.Quasicategories.EquivalenceCoreKanFibration

/-! The finite and coherent source inclusions test the same inner
fibrations between quasicategories. The forward direction only needs
the diagram in the base. The converse lifts the two outer horns
independently over their prescribed triangles in the base. -/
open CategoryTheory CategoryTheory.Limits Opposite SSet
open LeanFormalizations.Quasicategories LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial

namespace RSTT.RezkComparison
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 4096

namespace Weight

theorem initial : firstOuterHornInitialEdge.{u} 0 = horn₂₀.ι₀₁ := by
  apply (cancel_mono first).mp
  rw [first,firstOuterHornInitialEdge_ι,horn.ι_ι]
  congr 1
  ext i : 3
  fin_cases i <;> rfl

variable {X Y : SSet.{u}} [Y.Quasicategory] (p : X ⟶ Y) [InnerFibration p]

theorem liftEdge (h : HasLiftingProperty source p) : LiftsEquivalenceEdges p := by
  let : X.Quasicategory := quasicategory_of_innerFibration p
  intro x f hx i
  obtain ⟨d, rfl⟩ := (iff_extension f).mp i
  have sq : CommSq x source p d := ⟨by rw [source,Category.assoc]; exact hx⟩
  obtain ⟨k⟩ := (h.sq_hasLift sq).exists_lift
  exact ⟨edge ≫ k.l, (Category.assoc _ _ _).symm.trans k.fac_left,
    (Category.assoc _ _ _).trans (congrArg _ k.fac_right), inverse_of_map k.l⟩

theorem extendEdge (f : Δ[1] ⟶ X) (d : E ⟶ Y) (hf : f ≫ p = edge ≫ d)
    (hi : Nonempty (Edge.mk' (yonedaEquiv f)).InvStruct) : ∃ b : E ⟶ X, edge ≫ b = f ∧ b ≫ p = d := by
  have left : CommSq (fstHorn ≫ f) first p (l ≫ d) :=
    ⟨by rw [Category.assoc,hf,← Category.assoc,← squareL,Category.assoc]⟩
  have right : CommSq (sndHorn ≫ f) last p (r ≫ d) :=
    ⟨by rw [Category.assoc,hf,← Category.assoc,← squareR,Category.assoc]⟩
  obtain ⟨s⟩ := (hasLift_firstOuterHorn_of_invStruct p 0 left (by
    rw [initial,← Category.assoc,fst_edge,Category.id_comp]; exact hi)).exists_lift
  obtain ⟨t⟩ := (hasLift_lastOuterHorn_of_invStruct p 0 right (by
    rw [lastOuterHornFinalEdge_zero_eq,← Category.assoc,snd_edge,Category.id_comp]
    exact hi)).exists_lift
  refine ⟨glue f s.l t.l s.fac_left t.fac_left,glue_edge _ _,?_⟩
  exact Weight.ext ((glue_edge_assoc _ _ p).trans hf)
      ((glue_left_assoc _ _ p).trans s.fac_right)
      ((glue_right_assoc _ _ p).trans t.fac_right)

theorem liftDiagram (h : LiftsEquivalenceEdges p) : HasLiftingProperty source p := by
  constructor
  intro x d sq
  obtain ⟨f, hx, hf, hi⟩ := h x (edge ≫ d)
    (sq.w.trans (Category.assoc _ _ _)) (inverse_of_map d)
  obtain ⟨b,hb,hp⟩ := extendEdge p f d hf hi
  exact CommSq.HasLift.mk' ⟨b, by rw [source,Category.assoc,hb,hx], hp⟩

theorem lift_iff :
    HasLiftingProperty source p ↔ HasLiftingProperty coherentIso.sourceInclusion p := by
  have a := quasicategoryIsofibrations_iff_innerFibration_and_liftsEquivalenceEdges p
  rw [quasicategoryIsofibrations_iff] at a
  exact ⟨fun e => (a.mpr ⟨inferInstance,liftEdge p e⟩).2,
    fun e => liftDiagram p (a.mp ⟨inferInstance,e⟩).2⟩
end Weight

end
end RSTT.RezkComparison
