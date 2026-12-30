import HornLifts.Preserving.Vertex
import HigherToposTheory.Chapter3.UnmarkedCartesianEquivalence
import LeanFormalizations.Quasicategories.HomotopyPullbackConservativity

/-! From an inverse triangle in the nerve to an actual cylinder over the base. -/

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

theorem kan_iso_edge {A : SSet.{u}} [A.KanComplex] {x y : A _⦋0⦌} (e : Edge x y) :
    IsIso (HomotopyCategory.homMk e) := by
  apply (LeanFormalizations.Quasicategories.edge_mem_equivalenceCore_iff_isIso_homMk e).mp
  obtain ⟨g,hg⟩ := (bijective_comp_equivalenceCore_ι A A).2 (𝟙 A)
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋1⦌)) e.edge
  change (g.app (op ⦋1⦌) e.edge).1 = e.edge at h
  exact h ▸ (g.app (op ⦋1⦌) e.edge).2

theorem walk_back {A : SSet.{u}} [A.KanComplex] {x y : A _⦋0⦌} (e : Edge x y) :
    ∃ k : coherentIso ⟶ A, k.app _ coherentIso.x₀ = y ∧ k.app _ coherentIso.x₁ = x := by
  have := kan_iso_edge e
  exact LeanFormalizations.Quasicategories.exists_coherentIso_of_isomorphic_vertices
    (asIso (HomotopyCategory.homMk e)).symm

attribute [local instance] sharpSliceOrdinaryEnrichment

private theorem eval_at {A : MarkedSSetOver B} (f : K ⟶ (sharpMapOver A A : SSet.{u}))
    (k : K _⦋0⦌) :
    lift (SSet.const k) (𝟙 A.left.obj) ≫ ev f =
      (raw (B := B) (X := A) (Y := A) (ULift.up (f.app _ k))).left.hom := by
  rw [raw_ev,Category.id_comp]

private theorem descend {A : SSet.{u}} {x y : (SSet.uliftFunctor.{u+1,u}.obj A) _⦋0⦌}
    (e : Edge x y) : Nonempty (Edge (X := A) x.down y.down) :=
  ⟨Edge.mk e.edge.down (congrArg ULift.down e.src_eq) (congrArg ULift.down e.tgt_eq)⟩

theorem hom_kan (P : ambient B) (h : Vertical P) :
    (sharpMapOver (asSlice P) (asSlice P) : SSet.{u}).KanComplex := by
  let p : category B := ⟨P,h⟩
  change (sharpMapOver (asSlice p.1) (asSlice p.1) : SSet.{u}).KanComplex
  rw [← obj_forgetVertical p]
  let q := forgetVertical p
  have : (All q.cart q.π).KanComplex :=
    (isGreatest_kanSubcomplex_sharpMapOver_natural (bare q.π) q.cart).1
  change (HomSpace q.cart q.cart).KanComplex
  apply (kanComplex_iff_hornFilling _).2
  intro n i f
  let j := compare q.cart q.cart
  obtain ⟨g,hg⟩ := (kanComplex_iff_hornFilling (All q.cart q.π)).1 inferInstance n i (f ≫ j)
  exact ⟨g ≫ inv j,by rw [← Category.assoc,hg,Category.assoc,IsIso.hom_inv_id,Category.comp_id]⟩

theorem cylinder {P : ambient B} (h : Vertical P)
    {a b : (P ⟶[SSet.{u+1}] P) _⦋0⦌} (e : Edge a b) :
    ∃ H : (asSlice P).left.obj ⊗ coherentIso.{u} ⟶ (asSlice P).left.obj,
      H ≫ (asSlice P).hom.hom = fst _ _ ≫ (asSlice P).hom.hom ∧
      lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ H = (raw b).left.hom ∧
      lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ H = (raw a).left.hom := by
  let A := asSlice P
  let M := (sharpMapOver A A : SSet.{u})
  have : M.KanComplex := hom_kan P h
  obtain ⟨e'⟩ := descend (A := M) (x := a) (y := b) e
  obtain ⟨k,h₀,h₁⟩ := walk_back e'
  refine ⟨(β_ _ _).hom ≫ ev k,?_,?_,?_⟩
  · have w : ev k ≫ A.hom.hom = snd _ _ ≫ A.hom.hom :=
      congrArg MarkedSSet.Hom.hom (sharpMapOverEquiv _ A A k).2
    change (_ ≫ ev k) ≫ A.hom.hom = _
    rw [Category.assoc,w,braiding_hom_snd_assoc]
  · rw [← Category.assoc,lift_braiding_hom,eval_at k, h₀]
    rfl
  · rw [← Category.assoc,lift_braiding_hom,eval_at k, h₁]
    rfl

end RSTT.Grothendieck.HornLifts.Diagrams
