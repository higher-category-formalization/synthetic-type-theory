import HornLifts.Preserving.Core
import HigherToposTheory.Chapter1.KanFibrationComponentLifting

/-! Closure under homotopies and mixed arrows in a parameterized diagram. -/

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

open scoped SSet.modelCategoryQuillen

private theorem path_base (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    {a b : (HomSpace hp hq) _⦋0⦌} (e : Edge a b)
    (h : Carries (B := B) (presentation hp) (presentation hq) (ULift.up b)) :
    Carries (B := B) (presentation hp) (presentation hq) (ULift.up a) := by
  have m (x : (HomSpace hp hq) _⦋0⦌) :
      x ∈ (Subcomplex.range (includeMaps hp hq)).obj (op ⦋0⦌) ↔
      Carries (B := B) (presentation hp) (presentation hq) (ULift.up x) := by
    rw [map_range,mem_vertexSpannedSubcomplex_zero_iff]
  obtain ⟨g,hg⟩ := (m b).mpr h
  have : HomotopicalAlgebra.Fibration (includeMaps hp hq) := by
    have := forget_fibration hp hq
    unfold includeMaps
    infer_instance
  obtain ⟨k,hk,_⟩ := liftEndpointInComponent (includeMaps hp hq) e.edge 0 1 g
    (hg.trans e.tgt_eq.symm)
  exact (m a).mp ⟨k,hk.trans e.src_eq⟩

theorem carries_path {P Q : ambient B} (hP : Vertical P) (hQ : Vertical Q)
    {a b : (P ⟶[SSet.{u+1}] Q) _⦋0⦌} (e : Edge a b) (h : Carries P Q b) :
    Carries P Q a := by
  suffices hs : ∀ (X Y : category B)
      {a b : (X.1 ⟶[SSet.{u+1}] Y.1) _⦋0⦌}, Edge a b → Carries X.1 Y.1 b → Carries X.1 Y.1 a
      from hs ⟨P,hP⟩ ⟨Q,hQ⟩ e h
  intro X Y
  rw [← obj_forgetVertical X,← obj_forgetVertical Y]
  intro a b e h
  let p := (forgetVertical X).cart
  let q := (forgetVertical Y).cart
  exact path_base p q (a := a.down) (b := b.down) (Edge.mk e.edge.down
    (congrArg ULift.down e.src_eq) (congrArg ULift.down e.tgt_eq)) h

section
variable {C : SmallSimplicialCategory.{u}} {P : C → Prop}
  {R : ∀ p q : C, (p ⟶[SSet.{u}] q) _⦋0⦌ → Prop}
  (c : IsSimplicialSubcategoryData P R)
  (h : ∀ {p q : C}, P p → P q → ∀ {a b : (p ⟶[SSet.{u}] q) _⦋0⦌},
    Edge a b → R p q b → R p q a)

include h c in
theorem carries_triangle {x y z : (simplicialNerveFunctor.obj C) _⦋0⦌}
    (hx : P (coherentNerveVertexEquiv _ x)) (hy : P (coherentNerveVertexEquiv _ y))
    (hz : P (coherentNerveVertexEquiv _ z))
    {e : Edge x y} {f : Edge y z} {g : Edge x z}
    (s : Edge.CompStruct e f g)
    (he : NerveEdgeSatisfies R (SSet.yonedaEquiv.symm e.edge))
    (hf : NerveEdgeSatisfies R (SSet.yonedaEquiv.symm f.edge)) :
    NerveEdgeSatisfies R (SSet.yonedaEquiv.symm g.edge) := by
  have t := nonempty_edge_of_simplicialNerve_compStruct (C := forgetE C) s
  rw [product_vertex (C := C)] at t
  have ha := (edge_hom R e).mp he
  have hb := (edge_hom R f).mp hf
  refine (edge_hom R g).mpr ?_
  rw [coherentNerveVertexEquiv_eval] at hx hy hz
  let px := simplicialNerveVertexEquiv (forgetE C) x
  let py := simplicialNerveVertexEquiv (forgetE C) y
  let pz := simplicialNerveVertexEquiv (forgetE C) z
  exact h (p := px) (q := pz) hx hz t.some
    (c.comp (x := px) (y := py) (z := pz) hx hy hz _ _ ha hb)

end

end RSTT.Grothendieck.HornLifts.Diagrams
