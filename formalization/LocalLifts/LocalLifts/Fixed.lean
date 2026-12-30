import LocalLifts.Space
import HigherToposTheory.Chapter3.FinalVertexMarkedPrism

/-!
# Positive boundaries over a fixed edge

The first m steps of the terminal prism filtration attach inner
horns. At the last step the base simplex factors through the image
of the very last vertical edge. Hence the local test at this one
edge suffices, even if lifts do not exist at other targets.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open Opposite SSet HigherToposTheory
open HigherToposTheory.MarkedSSet (finalVertexPrismEdge finalEdge_comp_prismSimplex_last)
open LeanFormalizations.Quasicategories (lastOuterHornFinalEdge)
open scoped Simplicial

noncomputable section
universe u

namespace RSTT.Grothendieck.Dual.LocalLifts

variable {X S T : SSet.{u}} {p : X ⟶ S}

private theorem innerSteps (p : X ⟶ S) [InnerFibration p] (m : ℕ) :
    ∀ j ≤ m, HasLiftingProperty (Subcomplex.homOfLE (terminalPrism_le_stage m j)) p := by
  intro j
  induction j with
  | zero =>
    intro _
    have aux (B : (Δ[m] ⊗ Δ[1] : SSet.{u}).Subcomplex) (h : terminalPrism m ≤ B)
        (e : B = terminalPrism m) : HasLiftingProperty (Subcomplex.homOfLE h) p := by
      subst B
      rw [Subcomplex.homOfLE_refl]
      infer_instance
    exact aux _ _ (terminalPrismStage_zero m)
  | succ j ih =>
    intro hj
    let k : Fin (m + 1) := ⟨j, by omega⟩
    have : HasLiftingProperty (horn (m + 1) k.succ).ι p :=
      mem_innerFibrations p _ (horn_ι_mem_innerHornInclusions (Fin.succ_pos _)
        (by rw [Fin.lt_def]; exact Nat.lt_succ_of_le hj))
    have h₁ := ih (by omega)
    have h₂ := (terminalPrismStage_isPushout k).flip.hasLiftingProperty p
    rw [← Subcomplex.homOfLE_comp (terminalPrism_le_stage m j)
      (terminalPrismStage_le_succ k)]
    exact @HasLiftingProperty.of_comp_left _ _ _ _ _ _ _ _ _ p h₁ h₂

private theorem lastStep (n : ℕ)
    {d : (Λ[0 + n + 2, Fin.last (0 + n + 2)] : SSet.{u}) ⟶ X}
    {a : Δ[1] ⟶ S} (c : Δ[0 + n + 2] ⟶ (Δ[1] : SSet.{u}))
    (sq : CommSq d (horn _ _).ι p (c ≫ a)) (hc : stdSimplexLastEdge n ≫ c = 𝟙 _)
    (h : IsLocallyCartesianEdge p (lastOuterHornFinalEdge n ≫ d)) : sq.HasLift := by
  let e := lastOuterHornFinalEdge n ≫ d
  have ha : e ≫ p = a := by
    unfold e
    rw [Category.assoc, sq.w, ← Category.assoc, ← Category.assoc, hc, Category.id_comp]
  let b := (horn (0+n+2) (Fin.last _)).ι ≫ c
  have w : d ≫ p = b ≫ e ≫ p := by rw [ha]; unfold b; rw [Category.assoc, sq.w]
  let u := pullback.lift d b w
  have lifted : CommSq u (horn _ _).ι (pullback.snd p (e ≫ p)) c :=
    ⟨pullback.lift_snd _ _ _⟩
  have v : lastOuterHornFinalEdge n ≫ u = locallyCartesianEdgeLift p e := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
      unfold b
      rw [← Category.assoc]
      exact hc
  obtain ⟨l⟩ := ((isCartesianEdge_iff_hasLift_lastOuterHorn _ _).1 h n lifted v).exists_lift
  refine ⟨⟨⟨l.l ≫ pullback.fst _ _, ?_, ?_⟩⟩⟩
  · rw [← Category.assoc,l.fac_left,pullback.lift_fst]
  · rw [Category.assoc,pullback.condition,← Category.assoc,l.fac_right,ha]

private theorem fillPositive [InnerFibration p] (n : ℕ)
    {a : Δ[1] ⟶ S} {f : (terminalPrism (0+n+1) : SSet.{u}) ⟶ X}
    (sq : CommSq f (terminalPrism (0+n+1)).ι p (snd _ _ ≫ a))
    (z : Δ[1] ⟶ (terminalPrism (0+n+1) : SSet.{u}))
    (hz : z ≫ (terminalPrism _).ι = finalVertexPrismEdge (0+n+1))
    (h : IsLocallyCartesianEdge p (z ≫ f)) : sq.HasLift := by
  let m := 0+n+1
  let j := Fin.last m
  let U := terminalPrismStage.{u} m m
  let V := terminalPrismStage.{u} m (m+1)
  let i := Subcomplex.homOfLE (terminalPrism_le_stage.{u} m m)
  let t := (terminalPrismStage m m).lift _ (range_horn_le_terminalPrismStage.{u} j)
  let g : Δ[m] ⊗ Δ[1] ⟶ S := snd _ _ ≫ a
  have first : CommSq f i p (U.ι ≫ g) := ⟨by
    rw [← Category.assoc,Subcomplex.homOfLE_ι]; exact sq.w⟩
  obtain ⟨l⟩ := ((innerSteps p m m le_rfl).sq_hasLift first).exists_lift
  have last : CommSq (t ≫ l.l) (horn _ _).ι p ((prismSimplex j ≫ snd _ _) ≫ a) := by
    constructor
    rw [Category.assoc,l.fac_right,← Category.assoc,Subcomplex.lift_ι,Category.assoc]
    rfl
  have vt : lastOuterHornFinalEdge n ≫ t = z ≫ i := by
    apply (cancel_mono U.ι).1
    rw [Category.assoc,Subcomplex.lift_ι,Category.assoc,Subcomplex.homOfLE_ι,
      ← Category.assoc,hz]
    change stdSimplexLastEdge n ≫ prismSimplex j = _
    rw [stdSimplexLastEdge_eq]
    exact finalEdge_comp_prismSimplex_last m
  obtain ⟨w⟩ := (lastStep n _ last
    (by rw [← Category.assoc,stdSimplexLastEdge_eq,finalEdge_comp_prismSimplex_last,
      finalVertexPrismEdge,lift_snd])
    (by rw [← Category.assoc,vt,Category.assoc,l.fac_left]; exact h)).exists_lift
  let po := terminalPrismStage_isPushout.{u} j
  let d := po.desc w.l l.l w.fac_left
  have dv : d ≫ p = V.ι ≫ g := by
    apply po.hom_ext
    · rw [po.inl_desc_assoc,w.fac_right]; rfl
    · rw [po.inr_desc_assoc,l.fac_right]; rfl
  have : IsIso V.ι := by unfold V; rw [terminalPrismStage_last]; infer_instance
  refine ⟨⟨⟨inv V.ι ≫ d, ?_, ?_⟩⟩⟩
  · have inc : (terminalPrism m).ι =
        (i ≫ Subcomplex.homOfLE (terminalPrismStage_le_succ j)) ≫ V.ι := by
      rfl
    rw [inc,Category.assoc,IsIso.hom_inv_id_assoc,Category.assoc,po.inr_desc,l.fac_left]
  · rw [Category.assoc,dv,IsIso.inv_hom_id_assoc]

/-- A positive-dimensional boundary already includes the lift at
each vertex. The base edge is fixed, the target may still vary. -/
theorem positive_boundary [InnerFibration p] (n : ℕ) (r : Request p Δ[n+1])
    (a : Δ[1] ⟶ S) (e : snd _ _ ≫ a = r.base)
    (w : Witness (r.pre (boundary (n+1)).ι)) :
    ∃ v : Witness r, (boundary (n+1)).ι ▷ Δ[1] ≫ v.hom = w.hom := by
  let m := n+1
  let A := boundary.{u} m
  let T := (Δ[m] : SSet.{u})
  let P := terminalPrism.{u} m
  let po := Subcomplex.unionProd.isPushout A terminalEndpoint
  let i := Subcomplex.unionProd.ι₁ A terminalEndpoint
  let j := Subcomplex.unionProd.ι₂ A terminalEndpoint
  let t := fst T (terminalEndpoint : SSet.{u}) ≫ r.target
  have h : A.ι ▷ _ ≫ t = (A : SSet.{u}) ◁ terminalEndpoint.ι ≫ w.hom := by
    unfold t
    rw [whiskerRight_fst_assoc,terminal_face,Category.assoc,w.target]; rfl
  let f := po.desc t w.hom h
  have hi : i ≫ f = t := po.inl_desc _ _ _
  have hj : j ≫ f = w.hom := po.inr_desc _ _ _
  have sq : CommSq f P.ι p (snd _ _ ≫ a) := by
    constructor
    rw [e]
    apply po.hom_ext
    · rw [← Category.assoc,hi,← Category.assoc,Subcomplex.unionProd.ι₁_ι,
        terminal_face,Category.assoc,Category.assoc,r.endpoint]
    · rw [← Category.assoc,hj,← Category.assoc,Subcomplex.unionProd.ι₂_ι,w.over]; rfl
  let atBoundary (v : T _⦋0⦌) : (A : SSet.{u}) _⦋0⦌ :=
    ⟨v, by rw [show A = boundary (n+1) from rfl,boundary_obj_eq_univ 0 (n+1) (Nat.succ_pos _)]; trivial⟩
  let side (v : T _⦋0⦌) : Δ[1] ⟶ (A : SSet.{u}) ⊗ Δ[1] :=
    lift (SSet.const (atBoundary v)) (𝟙 _)
  have restrict (v : T _⦋0⦌) : side v ≫ A.ι ▷ Δ[1] = lift (SSet.const v) (𝟙 _) := by
    unfold side
    rw [lift_whiskerRight, SSet.const_comp]; rfl
  let z := side (stdSimplex.obj₀Equiv.symm (Fin.last m)) ≫ j
  have hz : z ≫ P.ι = finalVertexPrismEdge m := by
    unfold z
    rw [Category.assoc,Subcomplex.unionProd.ι₂_ι,restrict]; rfl
  have hz' : IsLocallyCartesianEdge p (z ≫ f) := by
    unfold z
    rw [Category.assoc,hj]
    exact w.localEdges _
  have can : ∀ k : ℕ, ∀ (f : (terminalPrism (k+1) : SSet.{u}) ⟶ X)
      (sq : CommSq f (terminalPrism (k+1)).ι p (snd _ _ ≫ a))
      (z : Δ[1] ⟶ (terminalPrism (k+1) : SSet.{u})),
      z ≫ (terminalPrism _).ι = finalVertexPrismEdge (k+1) →
      IsLocallyCartesianEdge p (z ≫ f) → sq.HasLift := by
    intro k
    rw [← Nat.zero_add k]
    exact fun _ sq z hz h ↦ fillPositive k sq z hz h
  obtain ⟨l⟩ := (can n f sq z hz hz').exists_lift
  have left : A.ι ▷ Δ[1] ≫ l.l = w.hom := by
    rw [← Subcomplex.unionProd.ι₂_ι A terminalEndpoint,Category.assoc,l.fac_left,hj]
  refine ⟨⟨l.l,l.fac_right.trans e,?_,?_⟩,left⟩
  · have ht : fst T (terminalEndpoint : SSet.{u}) ≫ ι₁ ≫ l.l = t := by
      rw [← Category.assoc,← terminal_face,← Subcomplex.unionProd.ι₁_ι A terminalEndpoint,
        Category.assoc,l.fac_left,hi]
    let u : (terminalEndpoint : SSet.{u}) _⦋0⦌ :=
      ⟨pt 1, (mem_terminalEndpoint _).2 (fun _ ↦ rfl)⟩
    simpa only [t,← Category.assoc,lift_fst,Category.id_comp] using
      congrArg (lift (𝟙 T) (SSet.const u) ≫ ·) ht
  · intro v
    rw [← restrict v,Category.assoc,left]
    exact w.localEdges _

/-- Only the degree-zero existence problem is left. -/
theorem fixed_of_vertices [InnerFibration p] (r : Request p T) (a : Δ[1] ⟶ S)
    (e : snd _ _ ≫ a = r.base) (h : ∀ k : Δ[0] ⟶ T, Nonempty (Witness (r.pre k))) :
    trivialKanFibrations (display r) := by
  apply display_trivial_of_boundary
  intro n k w
  cases n with
  | zero =>
    obtain ⟨v⟩ := h k
    refine ⟨v, ?_⟩
    have : IsInitial (boundary.{u} 0 : SSet.{u}) :=
      Subcomplex.isInitialBot.ofIso (Subcomplex.eqToIso boundary_zero.symm)
    have eq := this.hom_ext ((boundary 0).ι ≫ name v.hom v.localEdges) (name w.hom w.localEdges)
    simpa only [family_pre,family_name] using congrArg family eq
  | succ n =>
    exact positive_boundary n _ a (by
      change _ = k ▷ Δ[1] ≫ r.base
      rw [← e,← Category.assoc,whiskerRight_snd]) w

end RSTT.Grothendieck.Dual.LocalLifts
