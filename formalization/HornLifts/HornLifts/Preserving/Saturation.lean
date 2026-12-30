import HornLifts.Preserving.Selection
import LeanFormalizations.Quasicategories.ComponentSubcomplex

/-! The vertex test is constant along paths in the unrestricted diagram space. -/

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
variable {L T : SSet.{u+1}} {x y z : L _⦋0⦌}

def Good (F : L ⟶ unrestricted B) (e : Edge x y) : Prop :=
  NerveEdgeSatisfies Carries (SSet.yonedaEquiv.symm e.edge ≫ F ≫ fullInclusion B)

theorem Good.comp {F : L ⟶ unrestricted B}
    {e : Edge x y} {f : Edge y z} {g : Edge x z}
    (he : Good F e) (hf : Good F f) (s : Edge.CompStruct e f g) : Good F g := by
  unfold Good at *
  rw [SSet.yonedaEquiv_symm_comp] at he hf ⊢
  have t := unrestricted_vertices F
  exact carries_triangle (closed B) carries_path (t x) (t y) (t z)
    (s.map (F ≫ fullInclusion B)) he hf

variable {a b : T _⦋0⦌}
theorem good_vertical [T.KanComplex] (F : L ⊗ T ⟶ unrestricted B) (x : L _⦋0⦌)
    (e : Edge a b) : Good F (pair (Edge.id x) e) := by
  have t := (wide_iff _).mp (kan_lift (lift (SSet.const x) (𝟙 T) ≫ F))
    (SSet.yonedaEquiv.symm e.edge)
  rw [Category.assoc,SSet.yonedaEquiv_symm_comp] at t
  change NerveEdgeSatisfies Carries (SSet.yonedaEquiv.symm ((F ≫ fullInclusion B).app _
    ((SSet.const x : T ⟶ L).app _ e.edge,e.edge))) at t
  rw [degenerate] at t
  unfold Good
  rw [SSet.yonedaEquiv_symm_comp]
  exact t

theorem good_horizontal (F : L ⊗ T ⟶ unrestricted B) (e : Edge x y) (t : T _⦋0⦌) :
    Good F (pair e (Edge.id t)) ↔
    NerveEdgeSatisfies Carries (SSet.yonedaEquiv.symm e.edge ≫
      (lift (𝟙 L) (SSet.const t) ≫ F) ≫ fullInclusion B) := by
  rw [Category.assoc, SSet.yonedaEquiv_symm_comp]
  change _ ↔ NerveEdgeSatisfies Carries (SSet.yonedaEquiv.symm ((F ≫ fullInclusion B).app _
    (e.edge,(SSet.const t : L ⟶ T).app _ e.edge)))
  rw [degenerate]
  unfold Good
  rw [SSet.yonedaEquiv_symm_comp]
  rfl

theorem transport [T.KanComplex] (F : L ⊗ T ⟶ unrestricted B)
    (e : Edge x y) (i : Edge a b) (k : i.InvStruct)
    (h : Good F (pair e (Edge.id a))) : Good F (pair e (Edge.id b)) := by
  have t := h.comp (good_vertical F y i) (pair_triangle e i)
  refine (good_vertical F x k.inv).comp t ?_
  let c := Edge.CompStruct.idComp e
  let d := k.invHomId
  exact Edge.CompStruct.mk (c.simplex,d.simplex) (Prod.ext c.d₂ d.d₂)
    (Prod.ext c.d₀ d.d₀) (Prod.ext c.d₁ d.d₁)

end

open MonoidalClosed

instance unrestrictedCore_kan (B : SSet.{u}) (L : SSet.{u+1}) :
    (unrestrictedCore B L).KanComplex := by
  have := unrestricted_quasicategory B
  have : ((ihom L).obj (unrestricted B)).Quasicategory := functorSimplicialSet_quasicategory _ _
  exact equivalenceCore_kanComplex _

theorem selected_step {L : SSet.{u+1}} {a b : (unrestrictedCore B L) _⦋0⦌}
    (i : Edge a b) (h : Selected B L a) : Selected B L b := by
  obtain ⟨k⟩ := (isIso_homMk_iff_nonempty_invStruct i).mp (kan_iso_edge i)
  let F := uncurry (equivalenceCore ((ihom L).obj (unrestricted B))).ι
  intro e
  let a₁ := Edge.mk' (SSet.yonedaEquiv e)
  have t := good_horizontal F a₁ a
  have t' := good_horizontal F a₁ b
  change Good F _ ↔ NerveEdgeSatisfies Carries
    (SSet.yonedaEquiv.symm (SSet.yonedaEquiv e) ≫ diagramOf B L a ≫ fullInclusion B) at t
  change Good F _ ↔ NerveEdgeSatisfies Carries
    (SSet.yonedaEquiv.symm (SSet.yonedaEquiv e) ≫ diagramOf B L b ≫ fullInclusion B) at t'
  rw [Equiv.symm_apply_apply] at t t'
  exact t'.mp (transport F a₁ i k (t.mpr (h e)))

theorem selected_edge_iff {L : SSet.{u+1}} {a b : (unrestrictedCore B L) _⦋0⦌}
    (i : Edge a b) : Selected B L a ↔ Selected B L b := by
  obtain ⟨k,u,v⟩ := walk_back i
  exact ⟨selected_step i,fun h => by
    have t := selected_step (coherentIso.hom.map k)
    rw [u,v] at t
    exact t h⟩

open LeanFormalizations.Quasicategories
open scoped SSet.modelCategoryQuillen

def selectedComponents (B : SSet.{u}) (L : SSet.{u+1}) : π₀ (unrestrictedCore B L) → Prop :=
  π₀.lift (Selected B L) (fun _ _ i => propext (selected_edge_iff i))

theorem selected_components (B : SSet.{u}) (L : SSet.{u+1}) :
    selected B L = componentSubcomplex (selectedComponents B L) := rfl

instance selectedKan (B : SSet.{u}) (L : SSet.{u+1}) : (selected B L).toSSet.KanComplex :=
  componentSubcomplex_kanComplex (selectedComponents B L)

instance selected_fibration (B : SSet.{u}) (L : SSet.{u+1}) :
    HomotopicalAlgebra.Fibration (selected B L).ι :=
  componentSubcomplex_fibration (selectedComponents B L)

end RSTT.Grothendieck.HornLifts.Diagrams
