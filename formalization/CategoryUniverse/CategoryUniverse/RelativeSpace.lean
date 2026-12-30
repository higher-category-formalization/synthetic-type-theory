import CategoryUniverse.Relative
import HigherToposTheory.Chapter1.ProjectiveDiagramModel
import LeanFormalizations.CompleteSegalSpaces.BisimplicialReedyTrivialLifting

/-!
# Families of relative zero-row extensions

The discrete counit lifts over a complete Segal Reedy fibration, even
after taking its pushout product with a monomorphism of simplicial spaces.
Consequently the relative map of internal homs is a Reedy trivial fibration.
-/

open CategoryTheory Functor Limits MonoidalCategory MonoidalClosed Opposite MorphismProperty
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open scoped Simplicial LeanFormalizations.CompleteSegalSpaces

noncomputable section
namespace RSTT.CategoryUniverse

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {X Y Z : BisimplicialSet.{u}} {p : X ⟶ Y}

theorem counit_pushout_lifts (hp : IsReedyFibration p) (hx : IsCompleteSegalSpaceSpec X)
    (hy : IsCompleteSegalSpaceSpec Y) (hz : IsReedyFibrant Z)
    {A B : BisimplicialSet.{u}} (j : A ⟶ B) [Mono j]
    (P : (curriedTensor BisimplicialSet.{u}).PushoutObjObj
      (verticallyDiscreteAdjRowZero.counit.app Z) j) : HasLiftingProperty P.ι p := by
  let i := verticallyDiscreteAdjRowZero.counit.app Z
  let S := (Functor.flipping (C:=SimplexCategoryᵒᵖ) (D:=SimplexCategoryᵒᵖ) (E:=Type u)).functor
  apply (S.hasLiftingProperty_iff_of_isEquivalence _ _).mp
  apply hasLiftingProperty_of_categoricalAnodyneExtensions_relativeMatching
  · intro n
    let H := horizontalColumnFunctor.{u} n
    let Q : (curriedTensor SSet).PushoutObjObj (H.map i) (H.map j) :=
      { pt := H.obj P.pt
        inl := H.map P.inl
        inr := H.map P.inr
        isPushout := H.map_isPushout P.isPushout
        ι := H.map P.ι
        inl_ι := (H.map_comp _ _).symm.trans (congrArg H.map P.inl_ι)
        inr_ι := (H.map_comp _ _).symm.trans (congrArg H.map P.inr_ι) }
    have ha := categoricalAnodyneExtensions_horizontalColumn_verticallyDiscreteCounit hz n
    have : Mono (H.map i) := ha.1
    have : Mono (H.map j) := by
      rw [NatTrans.mono_iff_mono_app]
      intro m
      exact (NatTrans.mono_iff_mono_app (j.app m)).mp (inferInstance) (op ⦋n⦌)
    exact SSet.categoricalAnodyneExtensions_pushoutObjObjι Q (.inl ha.2)
  · exact relativeMatching_transpose hp hx hy

theorem extendRowOver_reedy (hp : IsReedyFibration p) (hx : IsCompleteSegalSpaceSpec X)
    (hy : IsCompleteSegalSpaceSpec Y) (hz : IsReedyFibrant Z)
    (P : internalHom.PullbackObjObj (verticallyDiscreteAdjRowZero.counit.app Z) p) :
    IsReedyTrivialFibration P.π := by
  rw [isReedyTrivialFibration_iff_rlp_monomorphisms]
  intro A B j hj
  have : Mono j := hj
  let Q := PushoutObjObj.ofHasPushout (curriedTensor BisimplicialSet.{u})
    (verticallyDiscreteAdjRowZero.counit.app Z) j
  exact (ParametrizedAdjunction.hasLiftingProperty_iff internalHomAdjunction₂ Q P).mp
    (counit_pushout_lifts hp hx hy hz j Q)

variable (Z)

private theorem restrict_natural :
    restrict Z X ≫ (ihom (rowZero.obj Z)).map (rowZero.map p) =
      rowZero.map ((ihom Z).map p) ≫ restrict Z Y := by
  let K := rowZero.obj Z
  let i : verticallyDiscrete.obj K ⟶ Z := verticallyDiscreteAdjRowZero.counit.app Z
  let e := rowZeroVerticallyDiscreteCotensorIso K
  have h := e.hom.naturality p
  dsimp only [Functor.comp_map] at h
  unfold restrict
  rw [Category.assoc, ← h, ← Category.assoc, ← rowZero.map_comp, ← (pre i).naturality p,
    rowZero.map_comp, Category.assoc]

/-- Compatible zero-row and base data, with their actual restriction maps. -/
abbrev ExtensionData (p : X ⟶ Y) :=
  pullback ((ihom (rowZero.obj Z)).map (rowZero.map p)) (restrict Z Y)

/-- Send a map to its restriction on zero rows together with its map over the base. -/
def restrictOver (p : X ⟶ Y) : rowZero.obj ((ihom Z).obj X) ⟶ ExtensionData Z p :=
  pullback.lift (restrict Z X) (rowZero.map ((ihom Z).map p)) (restrict_natural Z)

@[reassoc (attr := simp)]
theorem restrictOver_fst :
    restrictOver Z p ≫ pullback.fst _ _ = restrict Z X := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem restrictOver_snd :
    restrictOver Z p ≫ pullback.snd _ _ = rowZero.map ((ihom Z).map p) :=
  pullback.lift_snd _ _ _

variable {Z}

private theorem data_pullback
    (P : internalHom.PullbackObjObj (verticallyDiscreteAdjRowZero.counit.app Z) p) :
    IsPullback (rowZero.map P.fst ≫
        (rowZeroVerticallyDiscreteCotensorIso (rowZero.obj Z)).hom.app X)
      (rowZero.map P.snd) ((ihom (rowZero.obj Z)).map (rowZero.map p)) (restrict Z Y) := by
  let e := rowZeroVerticallyDiscreteCotensorIso (rowZero.obj Z)
  let := verticallyDiscreteAdjRowZero.{u}.isRightAdjoint
  exact (P.isPullback.map rowZero).of_iso (Iso.refl _) (e.app X) (Iso.refl _) (e.app Y)
    (Category.id_comp _).symm ((Category.comp_id _).trans (Category.id_comp _).symm)
    (e.hom.naturality p) (Category.id_comp _).symm

theorem extendRowOver_rlp (hp : IsReedyFibration p) (hx : IsCompleteSegalSpaceSpec X)
    (hy : IsCompleteSegalSpaceSpec Y) (hz : IsReedyFibrant Z) :
    (monomorphisms SSet).rlp (restrictOver Z p) := by
  let P := PullbackObjObj.ofHasPullback internalHom (verticallyDiscreteAdjRowZero.counit.app Z) p
  let e := (data_pullback P).isoPullback
  have he : rowZero.map P.π ≫ e.hom = restrictOver Z p := by
    apply pullback.hom_ext
    · rw [Category.assoc, IsPullback.isoPullback_hom_fst, restrictOver_fst, ← Category.assoc,
        ← rowZero.map_comp, P.π_fst]
      rfl
    · rw [Category.assoc, IsPullback.isoPullback_hom_snd, restrictOver_snd,
        ← rowZero.map_comp, P.π_snd]
      rfl
  exact ((monomorphisms SSet).rlp.arrow_mk_iso_iff
    (Arrow.isoMk (f := Arrow.mk (rowZero.map P.π)) (g := Arrow.mk (restrictOver Z p))
      (Iso.refl _) e ((Category.id_comp _).trans he.symm))).mp
    (rowZero_rlp_monomorphisms_of_isReedyTrivialFibration (extendRowOver_reedy hp hx hy hz P))

open HomotopicalAlgebra
attribute [local instance] HigherToposTheory.kanQuillenModelCategory

theorem extendRowOver_trivial (hp : IsReedyFibration p) (hx : IsCompleteSegalSpaceSpec X)
    (hy : IsCompleteSegalSpaceSpec Y) (hz : IsReedyFibrant Z) :
    trivialFibrations SSet (restrictOver Z p) := by
  rw [← cofibrations_rlp]
  exact extendRowOver_rlp hp hx hy hz

/-- A parameterized choice of compatible data has a trivial Kan fibration
of relative extensions, including when the parameter is the point. -/
theorem extension_trivial (hp : IsReedyFibration p) (hx : IsCompleteSegalSpaceSpec X)
    (hy : IsCompleteSegalSpaceSpec Y) (hz : IsReedyFibrant Z)
    {K : SSet.{u}} (w : K ⟶ ExtensionData Z p) :
    trivialFibrations SSet (pullback.snd (restrictOver Z p) w) :=
  (trivialFibrations SSet).of_isPullback (IsPullback.of_hasPullback _ _)
    (extendRowOver_trivial hp hx hy hz)

def mapPoint (b : Z ⟶ Y) : 𝟙_ SSet.{u} ⟶ rowZero.obj ((ihom Z).obj Y) :=
  rowZero.map (curry ((ρ_ Z).hom ≫ b))

private theorem mapPoint_post (b : Z ⟶ X) :
    mapPoint b ≫ rowZero.map ((ihom Z).map p) = mapPoint (b ≫ p) := by
  unfold mapPoint
  rw [← rowZero.map_comp, ← curry_natural_right, Category.assoc]

private theorem mapPoint_pre {U : BisimplicialSet.{u}} (i : U ⟶ Z) (b : Z ⟶ X) :
    mapPoint b ≫ rowZero.map ((pre i).app X) = mapPoint (i ≫ b) := by
  unfold mapPoint
  rw [← rowZero.map_comp, curry_pre_app, ← Category.assoc, rightUnitor_naturality, Category.assoc]

/-- The row datum represented by the given zero-row map, using the
same cotensor comparison as `restrict`. -/
def rowPoint (a : rowZero.obj Z ⟶ rowZero.obj X) :
    𝟙_ SSet.{u} ⟶ (ihom (rowZero.obj Z)).obj (rowZero.obj X) :=
  mapPoint ((verticallyDiscreteAdjRowZero.homEquiv _ _).symm a) ≫
    (rowZeroVerticallyDiscreteCotensorIso (rowZero.obj Z)).hom.app X

theorem rowPoint_restrict (b : Z ⟶ X) :
    mapPoint b ≫ restrict Z X = rowPoint (rowZero.map b) := by
  unfold restrict rowPoint
  rw [← Category.assoc, mapPoint_pre, Adjunction.homEquiv_counit]
  exact congrArg (fun m => mapPoint m ≫ _) (verticallyDiscreteAdjRowZero.counit.naturality b).symm

private theorem rowPoint_natural (a : rowZero.obj Z ⟶ rowZero.obj X) :
    rowPoint a ≫ (ihom (rowZero.obj Z)).map (rowZero.map p) =
      rowPoint (a ≫ rowZero.map p) := by
  have h := (rowZeroVerticallyDiscreteCotensorIso (rowZero.obj Z)).hom.naturality p
  dsimp only [Functor.comp_map] at h
  unfold rowPoint
  rw [Category.assoc, ← h, ← Category.assoc, mapPoint_post,
    Adjunction.homEquiv_naturality_right_symm]

def extensionPoint (a : rowZero.obj Z ⟶ rowZero.obj X) (b : Z ⟶ Y)
    (h : a ≫ rowZero.map p = rowZero.map b) : 𝟙_ SSet.{u} ⟶ ExtensionData Z p :=
  pullback.lift (rowPoint a) (mapPoint b)
    (by rw [rowPoint_natural, h, rowPoint_restrict])

theorem extensionPoint_fac {a : rowZero.obj Z ⟶ rowZero.obj X} {b : Z ⟶ Y}
    (h : a ≫ rowZero.map p = rowZero.map b)
    (g : Z ⟶ X) (ha : rowZero.map g = a) (hb : g ≫ p = b) :
    mapPoint g ≫ restrictOver Z p = extensionPoint a b h := by
  apply pullback.hom_ext
  · rw [Category.assoc, restrictOver_fst, rowPoint_restrict, ha, extensionPoint, pullback.lift_fst]
  · rw [Category.assoc, restrictOver_snd, mapPoint_post, hb, extensionPoint, pullback.lift_snd]

theorem extension_contractible (hp : IsReedyFibration p) (hx : IsCompleteSegalSpaceSpec X)
    (hy : IsCompleteSegalSpaceSpec Y) (hz : IsReedyFibrant Z)
    (a : rowZero.obj Z ⟶ rowZero.obj X) (b : Z ⟶ Y)
    (h : a ≫ rowZero.map p = rowZero.map b) :
    HasSimplicialHomotopyInverse (pullback.snd (restrictOver Z p) (extensionPoint a b h)) := by
  apply hasSimplicialHomotopyInverse_of_rlp_monomorphisms
  have ht := extension_trivial hp hx hy hz (extensionPoint a b h)
  rw [← cofibrations_rlp] at ht
  exact ht

end RSTT.CategoryUniverse
