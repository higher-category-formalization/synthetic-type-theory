import TriangulatedModel.ThickGlobal

/-! Characterize strictly comparison-local presheaves and remove
the mono assumption from the strict detection test. -/
open CategoryTheory Opposite Limits TinyInterval.Derived
open scoped Simplicial
namespace RSTT.IntervalSite
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {X Y Z : Spaces.{u}}

theorem chain_separates (h : Local Z) {f g : X ⟶ Z} (e : onChains.map f = onChains.map g) :
    f = g := by
  have hi : IsIso (onChains.map (equalizer.ι f g)) := by
    have := equalizer.ι_of_eq e
    rw [← equalizerComparison_comp_π]
    infer_instance
  exact (global_strict (covers_of_iso (equalizer.ι f g)) h).injective (equalizer.condition f g)

theorem local_unit_mono (h : Local Z) : Mono (includeChains.unit.app Z) := by
  constructor
  intro W f g a
  apply chain_separates h
  have : IsIso (onChains.map (includeChains.unit.app Z)) := unit_stable
  apply (cancel_mono (onChains.map (includeChains.unit.app Z))).mp
  rw [← Functor.map_comp,← Functor.map_comp,a]

theorem local_unit_iso (h : Local Z) : IsIso (includeChains.unit.app Z) := by
  let r : Z ⟶ fromChains.obj (onChains.obj Z) := includeChains.unit.app Z
  have : Mono r := local_unit_mono h
  have : IsIso (onChains.map r) := unit_stable
  have c := covers_of_iso r
  obtain ⟨l,e⟩ := (global_strict c h).surjective (𝟙 Z)
  change r ≫ l = 𝟙 Z at e
  refine ⟨l,e,(global_strict c (right_local (onChains.obj Z))).injective ?_⟩
  change r ≫ l ≫ r = r ≫ 𝟙 _
  rw [← Category.assoc,e,Category.id_comp,Category.comp_id]

theorem inverts_of_iso {U : Spaces.{u}} (m : Y ⟶ X)
    (r : Z ⟶ U) [IsIso r] (t : Cover.Inverts m U) : Cover.Inverts m Z := by
  constructor
  · intro f g e
    change m ≫ f = m ≫ g at e
    apply (cancel_mono r).mp
    apply t.injective
    change m ≫ f ≫ r = m ≫ g ≫ r
    rw [← Category.assoc,← Category.assoc,e]
  · intro g
    obtain ⟨f,e⟩ := t.surjective (g ≫ r)
    change m ≫ f = g ≫ r at e
    refine ⟨f ≫ inv r,?_⟩
    change m ≫ f ≫ inv r = g
    rw [← Category.assoc,e,Category.assoc,IsIso.hom_inv_id,Category.comp_id]

theorem inverts_all (m : Y ⟶ X) (z : Local Z) [IsIso (onChains.map m)] :
    Cover.Inverts m Z := by
  have := local_unit_iso z
  have t := (transfer m (onChains.obj Z)).mpr (by
    constructor
    · exact fun _ _ e => (cancel_epi _).mp e
    · exact fun g => ⟨inv _ ≫ g,IsIso.hom_inv_id_assoc _ _⟩)
  let r : Z ⟶ fromChains.obj (onChains.obj Z) := includeChains.unit.app Z
  exact inverts_of_iso m r t

theorem local_iff : Local Z ↔ IsIso (includeChains.unit.app Z) := by
  refine ⟨local_unit_iso,?_⟩
  intro hz X i j
  let r : Z ⟶ fromChains.obj (onChains.obj Z) := includeChains.unit.app Z
  have z : Local (fromChains.obj (onChains.obj Z)) := right_local _
  have t := z i j
  exact inverts_of_iso (incl i j) r t

theorem comparison_detection (m : Y ⟶ X) :
    IsIso (onChains.map m) ↔ ∀ Z : Spaces.{u}, Local Z → Cover.Inverts m Z :=
  ⟨fun _ _ z => inverts_all m z,fun h => stable m h⟩

end
end RSTT.IntervalSite
