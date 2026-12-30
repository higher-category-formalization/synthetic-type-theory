import LocalLifts.Comparison
import HigherToposTheory.Chapter3.MarkedPrismGenerators

/-!
# Relative extension with a varying base cylinder

Use the marked prism theorem for a side with minimal parameter marking.
The base map on the whole prism is prescribed. In particular it can
depend on time as well as on the parameter.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open Opposite SSet HigherToposTheory
open scoped Simplicial

noncomputable section
universe u

namespace RSTT.Grothendieck.Dual.LocalLifts

/-- Prescribe the two faces of a corner separately. -/
private theorem fillCorner {C : Type*} [Category* C] {O A B P D X S : C}
    {i : O ⟶ A} {j : O ⟶ B} {l : A ⟶ P} {r : B ⟶ P}
    {d : P ⟶ D} {p : X ⟶ S}
    (po : IsPushout i j l r) (h : HasLiftingProperty d p)
    (a : A ⟶ X) (b : B ⟶ X) (s : D ⟶ S)
    (e : i ≫ a = j ≫ b) (ha : a ≫ p = l ≫ d ≫ s) (hb : b ≫ p = r ≫ d ≫ s) :
    ∃ f : D ⟶ X, f ≫ p = s ∧ l ≫ d ≫ f = a ∧ r ≫ d ≫ f = b := by
  have sq : CommSq (po.desc a b e) d p s := by
    refine ⟨po.hom_ext ?_ ?_⟩
    · rw [← Category.assoc, po.inl_desc, ha]
    · rw [← Category.assoc, po.inr_desc, hb]
  obtain ⟨w⟩ := (h.sq_hasLift sq).exists_lift
  exact ⟨w.l, w.fac_right, by rw [w.fac_left, po.inl_desc], by rw [w.fac_left, po.inr_desc]⟩

variable {X S T : SSet.{u}} {p : X ⟶ S}

theorem terminal_face (T : SSet.{u}) :
    T ◁ terminalEndpoint.ι = fst _ _ ≫ ι₁ := by
  have h : terminalEndpoint.ι = SSet.const (pt 1) := by
    ext n x
    apply stdSimplex.ext
    intro j
    exact (mem_terminalEndpoint x.1).1 x.2 j
  apply CartesianMonoidalCategory.hom_ext
  · rw [whiskerLeft_fst, Category.assoc, ι₁_fst, Category.comp_id]
  · rw [whiskerLeft_snd, h, Category.assoc, ι₁_snd, SSet.comp_const, SSet.comp_const]; rfl

open MarkedSSet in
theorem extend (hp : IsCartesianFibration p) (A : T.Subcomplex) (r : Request p T)
    (w : Witness (r.pre A.ι)) : ∃ v : Witness r, A.ι ▷ Δ[1] ≫ v.hom = w.hom := by
  let endFace : flat.obj T ⊗ sharp.obj (terminalEndpoint : SSet.{u}) ⟶ natural p hp :=
    fst _ _ ≫ (flatHomEquiv T (natural p hp)).symm r.target
  let side : flat.obj (A : SSet.{u}) ⊗ sharp.obj Δ[1] ⟶ natural p hp :=
    tensorHomOfIsMarked w.hom ((isMarkedTensorHom_flat_sharp_iff _ _ _).2
      (fun t ↦ hp.isCartesianEdge_of_isLocallyCartesianEdge (w.localEdges t)))
  let base := (sharpHomEquiv (flat.obj T ⊗ sharp.obj Δ[1]) S).symm r.base
  have an := relativeMarkedPrismInclusions_le_markedAnodyne _
    (markedPrismInclusion_mem_relativeMarkedPrismInclusions T A)
  have lifting := rlp_markedAnodyne_naturalHom hp _ an
  have il : markedPrismι₁ A ≫ markedPrismInclusion (flat.obj T) A =
      flat.obj T ◁ terminalEndpointInclusion :=
    MarkedSSet.hom_ext (Subcomplex.unionProd.ι₁_ι A terminalEndpoint)
  have ir : markedPrismι₂ A ≫ markedPrismInclusion (flat.obj T) A =
      flat.map A.ι ▷ sharp.obj Δ[1] :=
    MarkedSSet.hom_ext (Subcomplex.unionProd.ι₂_ι A terminalEndpoint)
  obtain ⟨f, h, l, k⟩ := fillCorner (isPushout_markedPrism A) lifting endFace side base
    (by
      apply MarkedSSet.hom_ext
      change A.ι ▷ _ ≫ fst _ _ ≫ r.target =
        (A : SSet.{u}) ◁ terminalEndpoint.ι ≫ w.hom
      rw [whiskerRight_fst_assoc, terminal_face, Category.assoc, w.target]; rfl)
    (by
      rw [← Category.assoc, il]
      apply MarkedSSet.hom_ext
      change (fst _ _ ≫ r.target) ≫ p = T ◁ terminalEndpoint.ι ≫ r.base
      rw [terminal_face, Category.assoc, Category.assoc, r.endpoint])
    (by rw [← Category.assoc, ir]; exact MarkedSSet.hom_ext w.over)
  rw [← Category.assoc, il] at l
  rw [← Category.assoc, ir] at k
  let F : T ⊗ Δ[1] ⟶ X := f.hom
  refine ⟨⟨F, congrArg Hom.hom h, ?_, ?_⟩, congrArg Hom.hom k⟩
  · have e : T ◁ terminalEndpoint.ι ≫ F = fst _ _ ≫ r.target := congrArg Hom.hom l
    rw [terminal_face, Category.assoc] at e
    let t : (terminalEndpoint : SSet.{u}) _⦋0⦌ :=
      ⟨pt 1, (mem_terminalEndpoint _).2 (fun _ ↦ rfl)⟩
    simpa only [← Category.assoc, lift_fst, Category.id_comp] using
      congrArg (lift (𝟙 T) (SSet.const t) ≫ ·) e
  · intro t
    exact IsCartesianEdge.isLocallyCartesianEdge
      ((isMarkedTensorHom_flat_sharp_iff T (natural p hp) f.hom).1
        (isMarkedTensorHom_tensorHomUnderlying f) t)

end RSTT.Grothendieck.Dual.LocalLifts
