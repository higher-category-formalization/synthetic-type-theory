import LocalLifts.Prism

/-!
# The projection over requests

The universal assertion uses a Cartesian fibration. Its local version
only needs the pullback to a specified part of the base to be Cartesian.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open Opposite SSet HigherToposTheory
open scoped Simplicial

noncomputable section
universe u

namespace RSTT.Grothendieck.Dual.LocalLifts

variable {X S T U B : SSet.{u}} {p : X ⟶ S}

/-- Extend over a request that factors through a good part of the base.
The partial witness is given in the original total space. -/
theorem extendOver (g : B ⟶ S) (hg : IsCartesianFibration (pullback.snd p g))
    (A : T.Subcomplex) (r : Request p T) (b : T ⊗ Δ[1] ⟶ B) (e : b ≫ g = r.base)
    (w : Witness (r.pre A.ι)) :
    ∃ v : Witness r, A.ι ▷ Δ[1] ≫ v.hom = w.hom := by
  let q := pullback.snd p g
  let i := pullback.fst p g
  let y : T ⟶ pullback p g := pullback.lift r.target (ι₁ ≫ b)
    (by rw [Category.assoc,e,r.endpoint])
  let s : Request q T := ⟨b, y, (pullback.lift_snd _ _ _).symm⟩
  let l : (A : SSet.{u}) ⊗ Δ[1] ⟶ pullback p g :=
    pullback.lift w.hom (A.ι ▷ Δ[1] ≫ b) (by rw [Category.assoc, e]; exact w.over)
  have el : l ≫ i = w.hom := pullback.lift_fst _ _ _
  have h : ι₁ ≫ l = A.ι ≫ y := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, el, w.target]; unfold y; rw [pullback.lift_fst]; rfl
    · rw [Category.assoc, Category.assoc]; unfold l y; rw [pullback.lift_snd, pullback.lift_snd,
        ι₁_comp_assoc]
  have hl : LocalFamily q l := by
    intro t
    rw [isLocallyCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback p g),
      Category.assoc, el]
    exact w.localEdges t
  obtain ⟨v, hv⟩ := extend hg A s ⟨l,pullback.lift_snd _ _ _,h,hl⟩
  refine ⟨⟨v.hom ≫ i, ?_, ?_, ?_⟩, ?_⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc, v.over]
    exact e
  · rw [← Category.assoc, v.target]
    exact pullback.lift_fst _ _ _
  · intro t
    rw [← Category.assoc]
    exact (isLocallyCartesianEdge_iff_of_isPullback
      (IsPullback.of_hasPullback p g) _).1 (v.localEdges t)
  · change A.ι ▷ Δ[1] ≫ v.hom ≫ i = _
    rw [← Category.assoc, hv]
    exact el

private theorem liftMap {A : T.Subcomplex} {r : Request p T}
    (ext : ∀ w : Witness (r.pre A.ι),
      ∃ v : Witness r, A.ι ▷ Δ[1] ≫ v.hom = w.hom)
    (f : (A : SSet.{u}) ⟶ E p) (hf : f ≫ project p = A.ι ≫ r.classify) :
    ∃ a : T ⟶ E p, A.ι ≫ a = f ∧ a ≫ project p = r.classify := by
  rw [← Request.classify_pre] at hf
  obtain ⟨v,hv⟩ := ext (comparison _ ⟨f,hf⟩)
  let a := (comparison r).symm v
  refine ⟨a.1, family_injective ?_, a.2⟩
  rw [family_pre]
  change A.ι ▷ Δ[1] ≫ family (name v.hom v.localEdges) = family f
  rw [family_name]
  exact hv

/-- All boundaries lift over varying requests. -/
theorem project_trivial (hp : IsCartesianFibration p) : trivialKanFibrations (project p) := by
  refine (trivialKanFibrations_iff _).2 fun n ↦ ⟨fun {a b} sq ↦ ?_⟩
  let r := (Request.universal p).pre b
  have e : r.classify = b := by
    unfold r; rw [Request.classify_pre, classify_universal, Category.comp_id]
  obtain ⟨f,h,k⟩ := liftMap (extend hp (boundary n) r) a (by rw [e]; exact sq.w)
  exact ⟨⟨⟨f,h,k.trans e⟩⟩⟩

/-- The converse needs the inner fibration hypothesis. -/
theorem criterion [InnerFibration p] :
    trivialKanFibrations (project p) ↔ IsCartesianFibration p := by
  refine ⟨fun h ↦ ?_, project_trivial⟩
  have sel : Selection p := selection_iff_section.2 (exists_section_of_trivialKanFibrations h)
  exact (sel.pointwise.isCartesianFibration_tfae.out 1 2).2 sel.closed

/-- Restriction of the projection to all the input data of one request. -/
abbrev display (r : Request p T) := pullback.snd (project p) r.classify

theorem display_trivial_of_boundary (r : Request p T)
    (ext : ∀ n (k : Δ[n] ⟶ T) (w : Witness ((r.pre k).pre (boundary n).ι)),
      ∃ v : Witness (r.pre k), (boundary n).ι ▷ Δ[1] ≫ v.hom = w.hom) :
    trivialKanFibrations (display r) := by
  refine (trivialKanFibrations_iff _).2 fun n ↦ ⟨fun {a k} sq ↦ ?_⟩
  let A := boundary.{u} n
  let i := pullback.fst (project p) r.classify
  have ha : (a ≫ i) ≫ project p = A.ι ≫ (r.pre k).classify := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, sq.w, Category.assoc,
      Request.classify_pre]
  obtain ⟨f,h,hf⟩ := liftMap (ext n k) _ ha
  rw [Request.classify_pre] at hf
  refine ⟨⟨⟨pullback.lift f k hf, ?_, pullback.lift_snd _ _ _⟩⟩⟩
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst]; exact h
  · rw [Category.assoc, pullback.lift_snd]; exact sq.w.symm

theorem display_trivial_over (r : Request p T) (g : B ⟶ S)
    (hg : IsCartesianFibration (pullback.snd p g))
    (b : T ⊗ Δ[1] ⟶ B) (e : b ≫ g = r.base) : trivialKanFibrations (display r) := by
  apply display_trivial_of_boundary
  intro n k
  exact extendOver g hg _ _ (k ▷ Δ[1] ≫ b) (by rw [Category.assoc,e]; rfl)

/-- Over a fixed edge, only the fibration on that edge is involved. -/
theorem fixed_edge (r : Request p T) (a : Δ[1] ⟶ S)
    (ha : IsCartesianFibration (pullback.snd p a))
    (e : snd _ _ ≫ a = r.base) : trivialKanFibrations (display r) :=
  display_trivial_over r a ha _ e

end RSTT.Grothendieck.Dual.LocalLifts

theorem RSTT.Grothendieck.localLift_criterion {X S : SSet.{u}} (p : X ⟶ S) [InnerFibration p] :
    trivialKanFibrations (RSTT.Grothendieck.Dual.LocalLifts.project (opFunctor.map p)) ↔
    IsCocartesianFibration p := by
  have := RSTT.Grothendieck.oppositeInner p
  exact RSTT.Grothendieck.Dual.LocalLifts.criterion
