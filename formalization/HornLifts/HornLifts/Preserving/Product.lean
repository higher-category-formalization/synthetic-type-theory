import HornLifts.Preserving.Mixed

/-! Separate preservation in both coordinates implies joint preservation. -/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet HigherToposTheory
open scoped Simplicial

universe u
noncomputable section
namespace RSTT.Grothendieck.HornLifts.Diagrams
open Higher MarkedSSet
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1400
set_option maxHeartbeats 145000

variable {B X Y Z K : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B} {r : Z ⟶ B}

section
variable {L T : SSet.{u}}

def pair {x x' : L _⦋0⦌} {y y' : T _⦋0⦌} (e : Edge x x') (f : Edge y y') :
    Edge (X := L ⊗ T) (x,y) (x',y') :=
  Edge.mk (e.edge,f.edge) (Prod.ext e.src_eq f.src_eq) (Prod.ext e.tgt_eq f.tgt_eq)

theorem degenerate (x : L _⦋0⦌) (y : T _⦋1⦌) :
    (SSet.const x : T ⟶ L).app _ y = (Edge.id x).edge := by
  change L.map (⦋1⦌.const ⦋0⦌ 0).op x = L.map (SimplexCategory.σ 0).op x
  rw [Subsingleton.elim (⦋1⦌.const ⦋0⦌ 0) (SimplexCategory.σ 0)]

def pair_triangle {x x' : L _⦋0⦌} {y y' : T _⦋0⦌} (e : Edge x x') (f : Edge y y') :
    Edge.CompStruct (pair e (Edge.id y)) (pair (Edge.id x') f) (pair e f) := by
  let a := Edge.CompStruct.compId e
  let b := Edge.CompStruct.idComp f
  exact Edge.CompStruct.mk (a.simplex,b.simplex) (Prod.ext a.d₂ b.d₂) (Prod.ext a.d₀ b.d₀)
    (Prod.ext a.d₁ b.d₁)

variable {C : SmallSimplicialCategory.{u}} {P : C → Prop}
  {R : ∀ p q : C, (p ⟶[SSet.{u}] q) _⦋0⦌ → Prop}

theorem product_edges (c : IsSimplicialSubcategoryData P R)
    (h : ∀ {p q : C}, P p → P q → ∀ {a b : (p ⟶[SSet.{u}] q) _⦋0⦌},
      Edge a b → R p q b → R p q a)
    (F : L ⊗ T ⟶ simplicialNerveFunctor.obj C)
    (obj : ∀ k : (L ⊗ T) _⦋0⦌, P (coherentNerveVertexEquiv C (F.app _ k)))
    (row : ∀ t : T _⦋0⦌, ∀ e : Δ[1] ⟶ L,
      NerveEdgeSatisfies R (e ≫ lift (𝟙 L) (SSet.const t) ≫ F))
    (col : ∀ x : L _⦋0⦌, ∀ e : Δ[1] ⟶ T,
      NerveEdgeSatisfies R (e ≫ lift (SSet.const x) (𝟙 T) ≫ F)) (e : Δ[1] ⟶ L ⊗ T) :
    NerveEdgeSatisfies R (e ≫ F) := by
  let a := Edge.mk' (SSet.yonedaEquiv e).1
  let b := Edge.mk' (SSet.yonedaEquiv e).2
  let t := (pair_triangle a b).map F
  have s := carries_triangle c h (obj _) (obj _) (obj _) t
  have h₁ := row (T.δ 1 b.edge) (SSet.yonedaEquiv.symm a.edge)
  have h₂ := col (L.δ 0 a.edge) (SSet.yonedaEquiv.symm b.edge)
  rw [SSet.yonedaEquiv_symm_comp] at h₁ h₂
  change NerveEdgeSatisfies R (SSet.yonedaEquiv.symm (F.app _ (a.edge,
    (SSet.const (T.δ 1 b.edge) : L ⟶ T).app _ a.edge))) at h₁
  change NerveEdgeSatisfies R (SSet.yonedaEquiv.symm (F.app _ (
    (SSet.const (L.δ 0 a.edge) : T ⟶ L).app _ b.edge,b.edge))) at h₂
  rw [degenerate] at h₁ h₂
  have u := s h₁ h₂
  change NerveEdgeSatisfies R (SSet.yonedaEquiv.symm (F.app _ (SSet.yonedaEquiv e))) at u
  rwa [← SSet.yonedaEquiv_comp,Equiv.symm_apply_apply] at u

end

/-- For a family varying over a space, the condition is tested on its
individual diagrams. Mixed arrows are consequences of the two tests. -/
theorem parameter_iff {L T : SSet.{u+1}} [T.KanComplex] (f : L ⊗ T ⟶ unrestricted B) :
    (∃! g : L ⊗ T ⟶ preserving B, g ≫ wide B = f) ↔
    ∀ t : T _⦋0⦌, ∃! g : L ⟶ preserving B, g ≫ wide B = lift (𝟙 L) (SSet.const t) ≫ f := by
  constructor
  · rintro ⟨g,rfl,_⟩ t
    refine ⟨lift (𝟙 L) (SSet.const t) ≫ g,Category.assoc ..,fun y h => (cancel_mono (wide B)).mp ?_⟩
    rw [h,Category.assoc]
  · intro h
    apply (wide_iff f).mpr
    apply product_edges (closed B) carries_path _ (unrestricted_vertices f)
    · intro t e
      simpa only [Category.assoc] using (wide_iff _).mp (h t) e
    · intro x e
      simpa only [Category.assoc] using (wide_iff _).mp
        (kan_lift (lift (SSet.const x) (𝟙 T) ≫ f)) e

end RSTT.Grothendieck.HornLifts.Diagrams
