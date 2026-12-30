import TriangulatedModel.Identity
import HigherToposTheory.Chapter1.SimplicialLocalizedVertices

/-!
# Relative path induction

The same identity type used for modal transport factors the relative
diagonal by a trivial cofibration followed by an injective fibration.
Forgetting the second endpoint is a pullback of extension from a vertex.
-/
open CategoryTheory Opposite Limits
open TinyInterval.Derived
open scoped Simplicial

noncomputable section
namespace RSTT.Triangulated

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

open HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
attribute [local instance] kanQuillenModelCategory

open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
namespace Identity

abbrev vertex (b : Bool) : 𝟙_ SSet.{u} ⟶ pathWeight := chooseEnd b ≫ endInclusion

instance (b : Bool) : Mono (vertex.{u} b) := isTerminalTensorUnit.mono_from _

instance (b : Bool) : WeakEquivalence (vertex.{u} b) := by
  let e : Δ[0] ≅ 𝟙_ SSet.{u} := SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit
  rw [← weakEquivalence_precomp_iff e.hom, weakEquivalence_iff]
  exact simplicialGeometricWeakEquivalences_stdSimplex _

variable {X E B : Cubes.{u}}

abbrev singleton (X : Cubes.{u}) := still (𝟙_ SSet) X

instance singleton_iso (X : Cubes.{u}) : IsIso (singleton X) := by
  rw [isIso_iff_yoneda_map_bijective]
  intro Y
  have h (f : Y ⟶ X) :
      f ≫ singleton X = curry ((λ_ Y).hom ≫ f) := by
    rw [leftUnitor_hom, singleton, still, ← curry_natural_left, whiskerLeft_snd]
    rfl
  constructor
  · intro a b e
    change a ≫ singleton X = b ≫ singleton X at e
    rw [h, h] at e
    exact (cancel_epi (λ_ Y).hom).mp (curry_injective e)
  · intro g
    refine ⟨(λ_ Y).inv ≫ uncurry g, ?_⟩
    change _ ≫ singleton X = _
    rw [h, Iso.hom_inv_id_assoc, curry_uncurry]

abbrev evalAt (b : Bool) (E : Cubes.{u}) :=
  (pre (constant.map (vertex b))).app E

theorem evalAt_eq (b : Bool) (E : Cubes.{u}) : evalAt b E =
    (pre (constant.map endInclusion)).app E ≫ (pre (constant.map (chooseEnd b))).app E := by
  unfold evalAt vertex
  rw [Functor.map_comp, pre_map]
  rfl

variable (p : E ⟶ B)

theorem π_pre {K L : SSet.{u}} (i : K ⟶ L) :
    (problem i p).π ≫ (problem i p).fst = (pre (constant.map i)).app E :=
  (problem i p).π_fst

theorem π_post {K L : SSet.{u}} (i : K ⟶ L) :
    (problem i p).π ≫ (problem i p).snd = (exp L).map p :=
  (problem i p).π_snd

abbrev left := pullback.fst p p
abbrev right := pullback.snd p p
abbrev pair := data p (left p) (right p) pullback.condition
abbrev Path := space p (left p) (right p) pullback.condition
abbrev eval := over p (left p) (right p) pullback.condition
abbrev curve := value p (left p) (right p) pullback.condition

abbrev start := problem (vertex false) p

def base : E ⟶ (start p).pt :=
  pullback.lift (singleton E) (p ≫ still pathWeight B) (by
    change singleton E ≫ (exp (𝟙_ SSet)).map p =
      (p ≫ still pathWeight B) ≫ evalAt false B
    rw [singleton, still_natural, Category.assoc, evalAt, still_pre])

theorem path_ends (b : Bool) :
    curve p ≫ evalAt b E =
      eval p ≫ (if b then right p else left p) ≫ singleton E := by
  let d := pair p
  have w : curve p ≫ (boundary p).π = eval p ≫ d := pullback.condition
  have t : curve p ≫ (pre (constant.map endInclusion)).app E =
      eval p ≫ endpoints (left p) (right p) := by
    rw [← π_pre p endInclusion, ← Category.assoc, w, Category.assoc]
    exact congrArg (eval p ≫ ·) (pullback.lift_fst _ _ _)
  rw [evalAt_eq, ← Category.assoc, t, Category.assoc, endpoints_pre]

theorem path_base :
    curve p ≫ (exp pathWeight).map p = eval p ≫ left p ≫ p ≫ still pathWeight B := by
  have w : curve p ≫ (boundary p).π = eval p ≫ pair p := pullback.condition
  rw [← π_post p endInclusion, ← Category.assoc, w, Category.assoc, ← Category.assoc (left p)]
  exact congrArg (eval p ≫ ·) (pullback.lift_snd _ _ _)

theorem source_comm :
    curve p ≫ (start p).π = (eval p ≫ left p) ≫ base p := by
  apply (start p).isPullback.hom_ext
  · rw [Category.assoc, π_pre, Category.assoc, Category.assoc]
    change curve p ≫ evalAt false E = eval p ≫ left p ≫ base p ≫ pullback.fst _ _
    rw [path_ends, base, pullback.lift_fst]
    rfl
  · rw [Category.assoc, π_post, path_base]
    change _ = (eval p ≫ left p) ≫ base p ≫ pullback.snd _ _
    rw [base, pullback.lift_snd, Category.assoc]

theorem endpoints_of_source {g : X ⟶ (exp pathWeight).obj E} {a : X ⟶ E}
    (h : g ≫ (start p).π = a ≫ base p) :
    ∃ b : X ⟶ E, a ≫ p = b ≫ p ∧
      g ≫ (pre (constant.map endInclusion)).app E = endpoints a b ∧
      g ≫ (exp pathWeight).map p = a ≫ p ≫ still pathWeight B := by
  have h₀ : g ≫ evalAt false E = a ≫ singleton E := by
    have t := congrArg (· ≫ (start p).fst) h
    rw [Category.assoc, π_pre, Category.assoc] at t
    exact t.trans (congrArg (a ≫ ·) (pullback.lift_fst _ _ _))
  have hb : g ≫ (exp pathWeight).map p = a ≫ p ≫ still pathWeight B := by
    have t := congrArg (· ≫ (start p).snd) h
    rw [Category.assoc, π_post, Category.assoc] at t
    exact t.trans (congrArg (a ≫ ·) (pullback.lift_snd _ _ _))
  let b := g ≫ evalAt true E ≫ inv (singleton E)
  have h₁ : b ≫ singleton E = g ≫ evalAt true E := by
    unfold b
    rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  refine ⟨b, ?_, ?_, hb⟩
  · apply (cancel_mono (singleton B)).mp
    have n : (exp pathWeight).map p ≫ evalAt true B =
        evalAt true E ≫ (exp (𝟙_ SSet)).map p :=
      (pre (constant.map (vertex true))).naturality p
    rw [Category.assoc, Category.assoc b, singleton,
      ← still_natural _ p, ← Category.assoc b, h₁, Category.assoc, ← n,
      ← Category.assoc g, hb, Category.assoc, Category.assoc, evalAt, still_pre, still_natural]
  · apply endpoints_ext
    intro v
    rw [Category.assoc, ← evalAt_eq, endpoints_pre]
    cases v
    · exact h₀
    · exact h₁.symm

theorem curve_mono : Mono (curve p) := by
  constructor
  intro X f g h
  apply pullback.hom_ext h
  change f ≫ eval p = g ≫ eval p
  apply pullback.hom_ext
  · apply (cancel_mono (singleton E)).mp
    change ((f ≫ eval p) ≫ left p) ≫ singleton E = ((g ≫ eval p) ≫ left p) ≫ singleton E
    have t : curve p ≫ evalAt false E = eval p ≫ left p ≫ singleton E := path_ends p false
    rw [Category.assoc, Category.assoc f, Category.assoc, Category.assoc g, ← t, ← Category.assoc, h, Category.assoc]
  · apply (cancel_mono (singleton E)).mp
    change ((f ≫ eval p) ≫ right p) ≫ singleton E = ((g ≫ eval p) ≫ right p) ≫ singleton E
    have t : curve p ≫ evalAt true E = eval p ≫ right p ≫ singleton E := path_ends p true
    rw [Category.assoc, Category.assoc f, Category.assoc, Category.assoc g, ← t, ← Category.assoc, h, Category.assoc]

theorem lift_ends {g : X ⟶ (exp pathWeight).obj E} {a : X ⟶ E}
    (h : g ≫ (start p).π = a ≫ base p) :
    ∃ l, l ≫ curve p = g ∧ l ≫ eval p ≫ left p = a := by
  obtain ⟨b,e,w,hb⟩ := endpoints_of_source p h
  let k := pullback.lift a b e
  have ka : k ≫ left p = a := pullback.lift_fst _ _ _
  have kb : k ≫ right p = b := pullback.lift_snd _ _ _
  have c : g ≫ (boundary p).π = k ≫ pair p := by
    apply (boundary p).isPullback.hom_ext
    · rw [Category.assoc, π_pre, w, Category.assoc]
      change _ = k ≫ pair p ≫ pullback.fst _ _
      unfold pair data
      rw [pullback.lift_fst]
      apply endpoints_ext
      intro v
      rw [Category.assoc, endpoints_pre, endpoints_pre, ← Category.assoc]
      cases v
      · simp only [Bool.false_eq_true, ↓reduceIte, ka]
      · simp only [↓reduceIte, kb]
    · rw [Category.assoc, π_post, hb, Category.assoc]
      change _ = k ≫ pair p ≫ pullback.snd _ _
      unfold pair data
      rw [pullback.lift_snd, Category.assoc, ← Category.assoc k, ka]
  refine ⟨pullback.lift g k c, pullback.lift_fst _ _ _, ?_⟩
  rw [← Category.assoc]
  exact (congrArg (· ≫ left p) (pullback.lift_snd g k c)).trans ka

theorem source_square :
    IsPullback (curve p) (eval p ≫ left p) (start p).π (base p) :=
  have := curve_mono p
  IsPullback.mk' (source_comm p) (fun _ _ _ h _ => (cancel_mono (curve p)).mp h)
    (fun _ _ _ => lift_ends p)

abbrev diagonal := pullback.lift (𝟙 E) (𝟙 E) (show 𝟙 E ≫ p = 𝟙 E ≫ p from rfl)

theorem pair_diagonal : diagonal p ≫ pair p = data p (𝟙 E) (𝟙 E) rfl := by
  have ka : diagonal p ≫ left p = 𝟙 E := pullback.lift_fst _ _ _
  have kb : diagonal p ≫ right p = 𝟙 E := pullback.lift_snd _ _ _
  apply (boundary p).isPullback.hom_ext
  · rw [Category.assoc]
    change _ ≫ pair p ≫ pullback.fst _ _ = _ ≫ pullback.fst _ _
    rw [pair, data, data, pullback.lift_fst, pullback.lift_fst]
    apply endpoints_ext
    intro v
    rw [Category.assoc, endpoints_pre, endpoints_pre, ← Category.assoc]
    cases v
    · simp only [Bool.false_eq_true, ↓reduceIte, ka]
    · simp only [↓reduceIte, kb]
  · rw [Category.assoc]
    change _ ≫ pair p ≫ pullback.snd _ _ = _ ≫ pullback.snd _ _
    rw [pair, data, data, pullback.lift_snd, pullback.lift_snd,
      Category.assoc, ← Category.assoc (diagonal p), ka, Category.assoc]

def refl : E ⟶ Path p :=
  pullback.lift (𝟙 E ≫ still pathWeight E) (diagonal p) (by
    rw [Category.assoc, pair_diagonal]
    exact fixed_data p (𝟙 E))

theorem refl_over : refl p ≫ eval p = diagonal p := pullback.lift_snd _ _ _

theorem refl_trivial [Fibration p] : trivialCofibrations _ (refl p) := by
  have h : refl p ≫ eval p ≫ left p = 𝟙 E := by
    rw [← Category.assoc, refl_over]
    exact pullback.lift_fst _ _ _
  have e : trivialFibrations _ (eval p ≫ left p) :=
    (trivialFibrations _).of_isPullback (source_square p) (problem_trivial _)
  have : WeakEquivalence (eval p ≫ left p) := (weakEquivalence_iff _).mpr e.2
  exact ⟨(cofibration_iff _).mp ((cof_iff _).mpr (mono_of_mono_fac h)),
    (weakEquivalence_iff _).mp (weakEquivalence_of_postcomp_of_fac h)⟩

theorem induction [Fibration p] {D : Cubes.{u}} (q : D ⟶ Path p) [Fibration q]
    (d : E ⟶ D) (hd : d ≫ q = refl p) :
    ∃ J : Path p ⟶ D, refl p ≫ J = d ∧ J ≫ q = 𝟙 _ := by
  have : HasLiftingProperty (refl p) q :=
    MorphismProperty.hasLiftingProperty_of_wfs _ _ (refl_trivial p) (mem_fibrations q)
  let sq : CommSq d (refl p) q (𝟙 _) := ⟨hd.trans (Category.comp_id _).symm⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

end Identity
end RSTT.Triangulated
