import TwistedHCFP.Embedding
import HigherToposTheory.Chapter5.LocallySmallYoneda

/-!
# Yoneda in both variables

Use the classified twisted-arrow functor both for the Yoneda embedding
of A and for the mapping-space functor on presheaves. HCFP's large
presheaf comparison supplies the equivalence of the printed functors.
Transport it through both classifying comparisons, uncurry, and return
to the actual left fibrations on the product.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed
open LeanFormalizations.Quasicategories HigherToposTheory
open scoped Simplicial
namespace RSTT.NaturalYoneda
open TwistedTransfer RSTT.Simplicial.SpaceBridge
noncomputable section
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 4500

/-- Equivalent functors give naturally equivalent restrictions. A change
of universes or variance may be applied to the index first. -/
theorem restrict {B C : SSet.{u}} [C.Quasicategory] {f g : B ⟶ C}
    (h : AreHomotopic f g) (L : SSet.{u} ⥤ SSet.{v})
    (preserve : ∀ {K K' : SSet.{u}} {p : K ⟶ K'}, SSet.categoricalEquivalences p →
      SSet.categoricalEquivalences (L.map p))
    (D : SSet.{v}) [D.Quasicategory] :
    AreHomotopic ((pre (L.map f)).app D) ((pre (L.map g)).app D) := by
  obtain ⟨I,H,rfl,rfl⟩ := (areHomotopic_iff_areLeftHomotopic f g).1 h
  let r := (pre (L.map I.r)).app D
  let : ((ihom (L.obj B)).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom (L.obj I.obj)).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hr : SSet.categoricalEquivalences r :=
    (SSet.categoricalEquivalences_iff_pre _).1
      (preserve ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
        I.isCategoricalEquivalence_r)) D
  obtain ⟨k,_,hk⟩ := (SSet.categoricalEquivalences_iff_exists_inverse r).1 hr
  have section_eq (i : B ⟶ I.obj) (hi : i ≫ I.r = 𝟙 _) :
      AreHomotopic k ((pre (L.map i)).app D) := by
    have t : r ≫ (pre (L.map i)).app D = 𝟙 _ := by
      change (pre (L.map I.r) ≫ pre (L.map i)).app D = _
      rw [← pre_map, ← L.map_comp, hi, L.map_id, pre_id]
      rfl
    have e := AreHomotopic.comp_right ((pre (L.map i)).app D)
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hk)
    rwa [Category.assoc, t, Category.comp_id, Category.id_comp] at e
  rw [L.map_comp, L.map_comp, pre_map, pre_map, NatTrans.comp_app, NatTrans.comp_app]
  exact AreHomotopic.comp_left _
    ((section_eq _ I.i₀_comp_r).symm.trans (section_eq _ I.i₁_comp_r))

theorem uncurried {B C K : SSet.{u}} [C.Quasicategory] {f g : K ⟶ (ihom B).obj C}
    (h : AreHomotopic f g) : AreHomotopic (uncurry f) (uncurry g) := by
  let : (functorSimplicialSet B C).Quasicategory := functorSimplicialSet_quasicategory _ _
  rw [areHomotopic_iff_areLeftHomotopic, ← areLeftHomotopic_curry_iff, curry_uncurry,
    curry_uncurry, ← areHomotopic_iff_areLeftHomotopic]
  exact h

variable (A : SSet.{u})

abbrev small := (SSet.uliftFunctor.{u+1,u}).obj A
abbrev P := printedPresheaves A
abbrev up := SSet.uliftFunctor.{u+2,u+1}
abbrev index := up.obj (small A).op
abbrev domain := index A ⊗ up.obj (P A)
abbrev along := up.map (SSet.opFunctor.map (yoneda A))

/-- F ↦ (a ↦ Map(Ja,F)), computed with both twisted-arrow diagrams. -/
def byMaps : up.obj (P A) ⟶ printedPresheaves (small A) :=
  yoneda (P A) ≫ (pre (along A)).app spaces.{u+1}

/-- The actual classifier, obtained before fixing either variable. -/
def leftDiagram : domain A ⟶ spaces.{u+1} :=
  (along A ▷ up.obj (P A)) ≫ TwistedTransfer.hom (P A)

/-- Evaluation with the universe change required by the large presheaf category. -/
def rightDiagram : domain A ⟶ spaces.{u+1} :=
  Functor.LaxMonoidal.μ up (small A).op (P A) ≫
    up.map ((ihom.ev (small A).op).app spaces.{u}) ≫ spacesValueUniverseLift.{u}

theorem byMaps_uncurry : uncurry (byMaps A) = leftDiagram A := by
  rw [byMaps, uncurry_pre_app, TwistedTransfer.yoneda, uncurry_curry]
  rfl

theorem byValues_uncurry : uncurry (presheavesValueLift (small A)) = rightDiagram A := by
  rw [presheavesValueLift, uncurry_natural_right, simplicialULiftExpComparison,
    uncurry_curry, Category.assoc]
  rfl

variable [A.Quasicategory]

/-- A natural equivalence in the full functor category of presheaves. -/
theorem curried : AreHomotopic (byMaps A) (presheavesValueLift (small A)) := by
  let : (P A).Quasicategory := functorSimplicialSet_quasicategory _ _
  have h := restrict (natural A) (SSet.opFunctor ⋙ up)
    (fun {K K' p} e => categoricalEquivalences_uliftFunctor_map
      ((SSet.categoricalEquivalences_op_iff p).2 e)) spaces.{u+1}
  exact (AreHomotopic.comp_left (yoneda (P A)) h).trans
    ((AreHomotopic.comp_right _ (natural (P A))).trans (areHomotopic_presheafYonedaRestriction A))

/-- Simultaneous naturality over the product, including mixed simplices. -/
theorem both : AreHomotopic (leftDiagram A) (rightDiagram A) := by
  rw [← byMaps_uncurry, ← byValues_uncurry]
  exact uncurried (curried A)

/-- The twisted-arrow family itself, restricted along J in the source. -/
abbrev transformations :=
  (Over.pullback (along A ▷ up.obj (P A))).obj (familyOver (P A))

/-- One map over the product is a geometric weak equivalence after
*every* base change. The comparison is external to the object theory. -/
theorem universal : Rel (transformations A) (spec (rightDiagram A)) := by
  let : (P A).Quasicategory := functorSimplicialSet_quasicategory _ _
  have h := (realizes (P A)).trans (genericFamilyAt (homCode (P A)))
  exact (h.change (along A ▷ up.obj (P A))).trans
    ((Rel.iso ((Over.pullbackComp _ (TwistedTransfer.hom (P A))).app
      (Over.mk pointedSpacesProjection)).symm).trans
      (Rel.of_zigzag (pointedSpacesPullback_zigzag_of_areHomotopic (both A))))

abbrev inputBase : (small A).op ⊗ P A ⟶ sourceBase (P A) :=
  (SSet.opFunctor.map (yoneda A) ▷ P A) ≫ pack (P A)

abbrev actual := (Over.pullback (inputBase A)).obj (Over.mk (twisted (P A)))
abbrev eval := (ihom.ev (small A).op).app spaces.{u}
abbrev lower := inv (Functor.LaxMonoidal.μ up (small A).op (P A))

/-- A change of universe in the formation of the twisted-arrow pullback. -/
def twistedIso :
    (Over.post up).obj (actual A) ≅ (Over.pullback (lower A)).obj (transformations A) := by
  let : PreservesFiniteLimits up.{u} := liftLimits
  let U := Over.mk (up.map (twisted (P A)))
  let t := along A ▷ up.obj (P A)
  have h := IsPullback.map up (IsPullback.of_hasPullback (twisted (P A)) (inputBase A))
  have k : up.map (inputBase A) = lower A ≫ t ≫ input (P A) := by
    unfold inputBase lower t input along
    rw [Functor.LaxMonoidal.μ_natural_left_assoc, IsIso.inv_hom_id_assoc, Functor.map_comp]
  let e : (Over.post up).obj (actual A) ≅ (Over.pullback (up.map (inputBase A))).obj U :=
    Over.isoMk h.isoPullback h.isoPullback_hom_snd
  exact e ≪≫ eqToIso (congrArg (fun j => (Over.pullback j).obj U) k) ≪≫
    (Over.pullbackComp (lower A) (t ≫ input (P A))).app U ≪≫
    (Over.pullback (lower A)).mapIso ((Over.pullbackComp t (input (P A))).app U)

/-- The codomain lowers to the pullback of pointed spaces along ordinary
evaluation, with no lift on the values. -/
def evaluationIso :
    (Over.post up).obj (spec (eval A)) ≅ (Over.pullback (lower A)).obj (spec (rightDiagram A)) := by
  have k : up.map (eval A) ≫ spacesValueUniverseLift.{u} = lower A ≫ rightDiagram A := by
    rw [lower, rightDiagram, IsIso.inv_hom_id_assoc]
  exact pointedSpacesValueUniverseLiftPullbackIso (eval A) ≪≫
    eqToIso (congrArg (fun j => spec j) k) ≪≫
    (Over.pullbackComp (lower A) (rightDiagram A)).app (Over.mk pointedSpacesProjection)

/-- A *single* comparison of unlifted families over Aᵒᵖ × P(A), with
weak equivalences for arbitrary diagrams of indices and presheaves. -/
theorem naturalEvaluation : Rel (actual A) (spec (eval A)) :=
  Rel.down ((Rel.iso (twistedIso A)).trans
    (((universal A).change (lower A)).trans (.iso (evaluationIso A).symm)))

end
end RSTT.NaturalYoneda
