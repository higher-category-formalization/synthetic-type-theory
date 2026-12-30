import Cocartesian

/-!
# A simultaneous choice of local lifts

The family test in `Dual.Selection` is equivalent to the existence
of a choice commuting strictly with all changes of parameter.
The universal test object is the pullback of target evaluation
along the given map. All objects stay in the original universe.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open Opposite SSet HigherToposTheory
open scoped Simplicial

noncomputable section

universe u

namespace RSTT.Grothendieck.Dual

variable {X S T U : SSet.{u}} {p : X ⟶ S}

/-- Data to be lifted with parameter T, in Cartesian orientation. -/
structure Request (p : X ⟶ S) (T : SSet.{u}) where
  base : T ⊗ Δ[1] ⟶ S
  target : T ⟶ X
  endpoint : ι₁ ≫ base = target ≫ p

def Request.pre (r : Request p T) (k : U ⟶ T) : Request p U where
  base := k ▷ Δ[1] ≫ r.base
  target := k ≫ r.target
  endpoint := by rw [ι₁_comp_assoc, r.endpoint, Category.assoc]

/-- One choice for all families at once. Reindexing is equality
of simplicial maps. No splitting under composition of arrows is
required. -/
structure Cleavage (p : X ⟶ S) where
  liftFamily : ∀ {T : SSet.{u}}, Request p T → (T ⊗ Δ[1] ⟶ X)
  atTarget : ∀ {T} (r : Request p T), ι₁ ≫ liftFamily r = r.target
  over : ∀ {T} (r : Request p T), liftFamily r ≫ p = r.base
  locality : ∀ {T} (r : Request p T) (t : T _⦋0⦌),
    IsLocallyCartesianEdge p (lift (SSet.const t) (𝟙 _) ≫ liftFamily r)
  natural : ∀ {T U} (r : Request p T) (k : U ⟶ T),
    liftFamily (r.pre k) = k ▷ Δ[1] ≫ liftFamily r

namespace Request

private def swap (T U : SSet.{u}) : T ⊗ U ⟶ U ⊗ T := lift (snd _ _) (fst _ _)

private theorem swap_target (T : SSet.{u}) :
    lift (SSet.const (pt 1)) (𝟙 T) ≫ swap _ _ = ι₁ := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [swap, pt]

private theorem swap_natural (k : U ⟶ T) (A : SSet.{u}) :
    k ▷ A ≫ swap T A = swap U A ≫ A ◁ k := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [swap]

private theorem swap_involutive (T U : SSet.{u}) :
    swap T U ≫ swap U T = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [swap]

abbrev all (p : X ⟶ S) := pullback (evalAtVertex (pt 1) S) p

def universal (p : X ⟶ S) : Request p (all p) where
  base := swap _ _ ≫ uncurry (pullback.fst _ _)
  target := pullback.snd _ _
  endpoint := by
    have e : pullback.fst (evalAtVertex (pt 1) S) p ≫ evalAtVertex (pt 1) S =
        pullback.snd (evalAtVertex (pt 1) S) p ≫ p := pullback.condition
    rw [comp_evalAtVertex] at e
    rw [← Category.assoc]
    have hi : ι₁ ≫ swap (all p) Δ[1] = lift (SSet.const (pt 1)) (𝟙 _) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [swap, pt]
    rw [hi]
    exact e

def classify (r : Request p T) : T ⟶ all p :=
  pullback.lift (curry (swap _ _ ≫ r.base)) r.target (by
    rw [comp_evalAtVertex, uncurry_curry, ← Category.assoc, swap_target, r.endpoint])

theorem classify_target (r : Request p T) :
    r.classify ≫ (universal p).target = r.target :=
  pullback.lift_snd _ _ _

theorem classify_base (r : Request p T) :
    r.classify ▷ Δ[1] ≫ (universal p).base = r.base := by
  change r.classify ▷ Δ[1] ≫ swap _ _ ≫ uncurry (pullback.fst (evalAtVertex (pt 1) S) p) = _
  rw [← Category.assoc, swap_natural, Category.assoc, ← uncurry_natural_left,
      classify, pullback.lift_fst, uncurry_curry, ← Category.assoc,
      swap_involutive, Category.id_comp]

theorem classify_pre (r : Request p T) (k : U ⟶ T) :
    (r.pre k).classify = k ≫ r.classify := by
  apply pullback.hom_ext
  · rw [classify, Category.assoc, classify, pullback.lift_fst, pullback.lift_fst,
      ← curry_natural_left]
    change curry (swap _ _ ≫ k ▷ Δ[1] ≫ r.base) = _
    have hs : swap Δ[1] U ≫ k ▷ Δ[1] = Δ[1] ◁ k ≫ swap Δ[1] T := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [swap]
    rw [← Category.assoc, hs, Category.assoc]
  · rw [classify, Category.assoc, classify, pullback.lift_snd, pullback.lift_snd]
    rfl

end Request

/-- The universal test chooses one lift. Every other lift in the
cleavage is its restriction along the classifying map. -/
theorem Selection.uniform (h : Selection p) : Nonempty (Cleavage p) := by
  let q := Request.universal p
  obtain ⟨l, t, b, hl⟩ := h (Request.all p) q.base q.target q.endpoint
  refine ⟨⟨fun r ↦ r.classify ▷ Δ[1] ≫ l, ?_, ?_, ?_, ?_⟩⟩
  · intro T r
    rw [ι₁_comp_assoc, t]
    exact r.classify_target
  · intro T r
    rw [Category.assoc, b]
    exact r.classify_base
  · intro T r x
    rw [← Category.assoc, lift_whiskerRight, SSet.const_comp]
    exact hl _
  · intro T U r k
    rw [Request.classify_pre, comp_whiskerRight, Category.assoc]

theorem selection_iff : Selection p ↔ Nonempty (Cleavage p) := by
  refine ⟨Selection.uniform, ?_⟩
  rintro ⟨c⟩ T b y h
  let r : Request p T := ⟨b,y,h⟩
  exact ⟨c.liftFamily r, c.atTarget r, c.over r, c.locality r⟩

end RSTT.Grothendieck.Dual

theorem RSTT.Grothendieck.uniform_iff {X S : SSet.{u}} {p : X ⟶ S} [InnerFibration p] :
    Nonempty (RSTT.Grothendieck.Dual.Cleavage (opFunctor.map p)) ↔
      IsCocartesianFibration p :=
  RSTT.Grothendieck.Dual.selection_iff.symm.trans RSTT.Grothendieck.coherent_iff
