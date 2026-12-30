import HornLifts.Preserving.Cylinder

/-! The non-full inclusion identifies the maximal subgroupoids. -/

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

theorem carries_inverse {P Q : ambient B} (hP : Vertical P) (hQ : Vertical Q)
    {f : (P ⟶[SSet.{u+1}] Q) _⦋0⦌} {g : (Q ⟶[SSet.{u+1}] P) _⦋0⦌}
    (a : Edge (idVertex P) (compVertex f g)) (b : Edge (idVertex Q) (compVertex g f)) :
    Carries P Q f := by
  obtain ⟨U,u,h₀,h₁⟩ := cylinder hP a
  obtain ⟨V,v,k₀,k₁⟩ := cylinder hQ b
  rw [raw_id] at h₁ k₁
  rw [raw_comp] at h₀ k₀
  have hf : (raw f).left.hom ≫ (asSlice Q).hom.hom = (asSlice P).hom.hom :=
    congrArg MarkedSSet.Hom.hom (Over.w (raw f))
  have hg : (raw g).left.hom ≫ (asSlice P).hom.hom = (asSlice Q).hom.hom :=
    congrArg MarkedSSet.Hom.hom (Over.w (raw g))
  intro e he
  apply (local_cart hQ.1 _).mpr
  exact isCartesianEdge_comp_of_coherentInverse hP.1 hQ.1 hf hg U V u v h₀ h₁ k₀ k₁
    ((local_cart hP.1 _).mp he)

/-- The inverse triangles in the ambient nerve force a map between
vertical presentations to preserve the local horn condition. -/
theorem carries_equivalence {x y : (slice B) _⦋0⦌}
    (hx : Vertical (coherentNerveVertexEquiv _ x)) (hy : Vertical (coherentNerveVertexEquiv _ y))
    {e : Edge x y} (h : e.InvStruct) :
    NerveEdgeSatisfies Carries (SSet.yonedaEquiv.symm e.edge) := by
  refine (edge_hom (C := ambient B) Carries e).mpr ?_
  rw [coherentNerveVertexEquiv_eval (C := ambient B) x] at hx
  rw [coherentNerveVertexEquiv_eval (C := ambient B) y] at hy
  obtain ⟨u⟩ := inverse_triangle (C := ambient B) h.homInvId
  obtain ⟨v⟩ := inverse_triangle (C := ambient B) h.invHomId
  exact carries_inverse (P := simplicialNerveVertexEquiv (forgetE (ambient B)) x)
    (Q := simplicialNerveVertexEquiv (forgetE (ambient B)) y) hx hy
    (f := asVertex (C := ambient B) e) (g := asVertex (C := ambient B) h.inv) u v

theorem all_equivalence {x y : (unrestricted B) _⦋0⦌} {e : Edge x y}
    (h : e.InvStruct) :
    NerveEdgeSatisfies Carries (SSet.yonedaEquiv.symm e.edge ≫ fullInclusion B) := by
  rw [SSet.yonedaEquiv_symm_comp]
  have t := unrestricted_vertices (𝟙 (unrestricted B))
  rw [Category.id_comp] at t
  exact carries_equivalence (e := e.map (fullInclusion B)) (t x) (t y) (h.map (fullInclusion B))

open LeanFormalizations.Quasicategories (edge_mem_equivalenceCore_iff_isIso_homMk)

/-- Restricting arrows does not change the diagram functor on Kan parameters. -/
theorem kan_lift {K : SSet.{u+1}} [K.KanComplex] (f : K ⟶ unrestricted B) :
    ∃! g : K ⟶ preserving B, g ≫ wide B = f := by
  let := unrestricted_quasicategory B
  apply (wide_iff f).mpr
  intro e
  obtain ⟨g,hg⟩ := (bijective_comp_equivalenceCore_ι (unrestricted B) K).2 f
  change g ≫ (equivalenceCore (unrestricted B)).ι = f at hg
  let a := SSet.yonedaEquiv (e ≫ f)
  have ha : a ∈ (equivalenceCore (unrestricted B)).obj (op ⦋1⦌) := by
    unfold a
    rw [← hg,← Category.assoc,SSet.yonedaEquiv_comp]
    exact (SSet.yonedaEquiv (e ≫ g)).2
  obtain ⟨h⟩ := (isIso_homMk_iff_nonempty_invStruct _).mp
    ((edge_mem_equivalenceCore_iff_isIso_homMk (Edge.mk' a)).mp ha)
  have t := all_equivalence h
  change NerveEdgeSatisfies Carries (SSet.yonedaEquiv.symm a ≫ fullInclusion B) at t
  rwa [show SSet.yonedaEquiv.symm a = _ from Equiv.symm_apply_apply _ (e ≫ f),Category.assoc] at t

/-- The actual inclusion induces a strict isomorphism of maximal subgroupoids. -/
instance core_iso (B : SSet.{u}) : IsIso (equivalenceCoreMap (wide B)) := by
  have := preserving_quasicategory B
  have := unrestricted_quasicategory B
  let D := (equivalenceCore (unrestricted B)).toSSet
  have : D.KanComplex := equivalenceCore_kanComplex _
  obtain ⟨g,hg,_⟩ := kan_lift (equivalenceCore (unrestricted B)).ι
  obtain ⟨r,hr⟩ := (bijective_comp_equivalenceCore_ι (preserving B) D).2 g
  change r ≫ (equivalenceCore (preserving B)).ι = g at hr
  refine ⟨r,?_,?_⟩
  · apply (cancel_mono (equivalenceCore (preserving B)).ι).mp
    apply (cancel_mono (wide B)).mp
    rw [Category.assoc _ r _,hr,Category.assoc,hg,equivalenceCoreMap_ι,Category.id_comp]
  · apply (cancel_mono (equivalenceCore (unrestricted B)).ι).mp
    rw [Category.assoc,equivalenceCoreMap_ι,← Category.assoc,hr,hg,Category.id_comp]

end RSTT.Grothendieck.HornLifts.Diagrams
