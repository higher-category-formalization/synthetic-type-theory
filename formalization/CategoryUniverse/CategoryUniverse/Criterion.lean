import CategoryUniverse.Principle

/-! Classification starting with an arbitrary small ordinary name. -/
open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial
namespace RSTT.CategoryUniverse
open Simplicial.Transfer Simplicial.Transfer.Double Simplicial.Transfer.Reedy
open Simplicial.Split Simplicial.Families Simplicial.DirectedUniverse.Modal.Resolved
open World World.Categories Simplicial.DirectedUniverse.Modal.OpenCodes.Geometry
open RSTT.RezkComparison RSTT.Simplicial.Split.Classified
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 185000
set_option maxRecDepth 5100
open Grothendieck.HornLifts Simplicial.UniverseExtension
open Simplicial.Families.Universe Simplicial.Split.Parameter
open Simplicial.DirectedUniverse.Inverse
open HomotopicalAlgebra MorphismProperty

namespace Stability

variable {X Y : BisimplicialSet.{u}} {p : X ⟶ Y}

theorem total (hp : Relative p) (h : IsCompleteSegalSpaceSpec Y) :
    IsCompleteSegalSpaceSpec X := by
  refine ⟨⟨isReedyFibrant_of_isReedyFibration hp.reedy h.1.1,?_⟩,?_⟩
  · intro n i h₀ h₁
    rw [← SSet.rlp_monomorphisms]
    refine horizontalRestriction_rlp_of_relative _ _ (hp.inner n i h₀ h₁) ?_
    rw [SSet.rlp_monomorphisms]
    exact h.1.2 n i h₀ h₁
  · change SSet.modelCategoryQuillen.I.rlp (horizontalRestriction X SSet.coherentIso.sourceInclusion)
    rw [← SSet.rlp_monomorphisms]
    refine horizontalRestriction_rlp_of_relative _ _ hp.rezk ?_
    rw [SSet.rlp_monomorphisms]
    exact h.2

private theorem lifts (i : X ⟶ Y) (r : Y ⟶ X) (e : i ≫ r = 𝟙 X)
    {A B : BisimplicialSet.{u}} (k : A ⟶ B)
    (t : IsReedyTrivialFibration ((pre k).app Y)) :
    IsReedyTrivialFibration ((pre k).app X) := by
  have ret : RetractArrow ((pre k).app X) ((pre k).app Y) :=
    { i := CategoryTheory.Arrow.homMk ((ihom B).map i) ((ihom A).map i) ((pre k).naturality i)
      r := CategoryTheory.Arrow.homMk ((ihom B).map r) ((ihom A).map r) ((pre k).naturality r)
      retract := by ext <;> simp [← Functor.map_comp,e] }
  rw [isReedyTrivialFibration_iff_rlp_monomorphisms] at *
  exact MorphismProperty.of_retract ret t

theorem retract (i : X ⟶ Y) (r : Y ⟶ X) (e : i ≫ r = 𝟙 X)
    (hx : IsReedyFibrant X) (hy : IsCompleteSegalSpaceSpec Y) :
    IsCompleteSegalSpaceSpec X := by
  obtain ⟨_,s,t⟩ := (a25 _).mp hy
  exact (a25 _).mpr ⟨hx,lifts i r e _ s,lifts i r e _ t⟩

theorem of_weak (hx : IsReedyFibrant X) (hy : IsCompleteSegalSpaceSpec Y)
    (w : ReedyTotal.weak p) : IsCompleteSegalSpaceSpec X := by
  obtain ⟨M,c⟩ := compatible.{u}
  let _ := M
  have fibrant {A : BisimplicialSet.{u}} (ha : IsReedyFibrant A) : IsFibrant A :=
    (isFibrant_iff A).mpr ((c.fib _).mpr
      ((isReedyFibration_iff_isReedyFibrant_of_isTerminal terminalIsTerminal _).mpr ha))
  have := fibrant hx
  have := fibrant hy.1.1
  have : WeakEquivalence p := (weakEquivalence_iff _).mpr (c.weak.symm ▸ w)
  let d : FibrantBrownFactorization p := Classical.arbitrary _
  have b {K L : SSet.{u}} (i : K ⟶ L) [Mono i] := (isReedyTrivialFibration_iff_relativeHorizontalRestriction_mono d.p).mp
    ((c.triv _).mp (mem_trivialFibrations _)) i
  let : Mono SSet.coherentIso.sourceInclusion.{u} := SSet.stdSimplex.isTerminalObj₀.mono_from _
  exact retract d.i d.r d.i_r hx (total (p:=d.p)
    ⟨(c.fib d.p).mp inferInstance,fun _ _ _ _ => b _,b _⟩ hy)

end Stability

namespace OrdinaryFamilies
variable {T : Double.{u+1}} (a : Hom T Codes.U.{u})

/-- Iso-innerness on the full display and the relative tiny condition. -/
def passes : Prop :=
  Relative (Reedy.map (domain a).projection) ∧
    ∃ r : SSet.InnerFibration (projection a), @admitted T a r

theorem fibrant (h : IsCompleteSegalSpaceSpec (Reedy.obj T)) :
    IsReedyFibrant (Reedy.obj (domain a).total) :=
  isReedyFibrant_of_isReedyFibration (pull_fibration _ _ (domain a).d.ok) h.1.1

theorem criterion (h : IsCompleteSegalSpaceSpec (Reedy.obj T)) :
    passes a ↔ ∃ d : Hom T codes.{u}, Nonempty (Deformation a (SmallCodes.forget.comp d)) := by
  constructor
  · rintro ⟨r,i,w⟩
    exact (classified_iff a h (Stability.total r h)).mp w
  · rintro ⟨d,e⟩
    obtain ⟨m,v⟩ := (path_iff a d).mp e
    have t := Stability.of_weak (p:=Reedy.map (application a d m)) (fibrant a h)
      (complete_decode d h) ((internal_iff a d m).mp v)
    exact ⟨isoInner a h t,inner a h t,(classification a h t).mpr ⟨d,m,v⟩⟩


theorem fixed (h : IsCompleteSegalSpaceSpec (Reedy.obj T)) (d : Hom T codes.{u}) :
    Nonempty (Deformation a (SmallCodes.forget.comp d)) ↔
      passes a ∧ Nonempty (Grothendieck.Straightening.Comparison (projection a) (Elements.code d)) := by
  constructor
  · intro e
    have r := (criterion a h).mpr ⟨d,e⟩
    exact ⟨r,(comparison_iff a h (Stability.total r.1 h) d).mp e⟩
  · rintro ⟨r,c⟩
    exact (comparison_iff a h (Stability.total r.1 h) d).mpr c

theorem determines (h : IsCompleteSegalSpaceSpec (Reedy.obj T)) (d d' : Hom T codes.{u})
    (e : Deformation a (SmallCodes.forget.comp d)) :
    Nonempty (Deformation a (SmallCodes.forget.comp d')) ↔ AreHomotopic (Elements.code d) (Elements.code d') :=
  unique a h (Stability.total ((criterion a h).mpr ⟨d,⟨e⟩⟩).1 h) d d' e

theorem reindex {W : Double.{u+1}} (r : Hom W T) (d : Hom T codes.{u})
    (e : Deformation a (SmallCodes.forget.comp d)) :
    Nonempty (Deformation (a.comp r) (SmallCodes.forget.comp (d.comp r))) :=
  ⟨⟨e.run.comp (Double.tensor r (.id _)),congrArg (fun t => Hom.comp t r) e.start,
    congrArg (fun t => Hom.comp t r) e.finish⟩⟩

theorem stable {W : Double.{u+1}} (h : IsCompleteSegalSpaceSpec (Reedy.obj T))
    (k : IsCompleteSegalSpaceSpec (Reedy.obj W)) (r : Hom W T) (v : passes a) :
    passes (a.comp r) := by
  obtain ⟨d,⟨e⟩⟩ := (criterion a h).mp v
  exact (criterion _ k).mpr ⟨d.comp r,reindex a r d e⟩

end OrdinaryFamilies
end
end RSTT.CategoryUniverse
