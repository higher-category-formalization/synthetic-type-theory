import HornLifts.Preserving.Embedding

/-! The full subcategory on the very same objects. -/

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

theorem allMaps (B : SSet.{u}) :
    IsSimplicialSubcategoryData (C := ambient B) Vertical (fun _ _ _ => True) :=
  ⟨fun _ _ => trivial,fun _ _ _ _ _ _ _ => trivial⟩

abbrev unrestrictedCategory (B : SSet.{u}) := (allMaps B).simplicialSubcategory
abbrev unrestricted (B : SSet.{u}) := simplicialNerveFunctor.obj (unrestrictedCategory B)
abbrev fullInclusion (B : SSet.{u}) :=
  simplicialNerveFunctor.map (allMaps B).simplicialSubcategoryInclusion

instance full_mono (B : SSet.{u}) : Mono (fullInclusion B) := by
  unfold fullInclusion
  rw [← (allMaps B).simplicialSubcategoryNerveIso_hom_ι]
  infer_instance

theorem unrestricted_iff {K : SSet.{u+1}} (f : K ⟶ slice B) :
    (∃! g : K ⟶ unrestricted B, g ≫ fullInclusion B = f) ↔
      ∀ k : K _⦋0⦌, Vertical (coherentNerveVertexEquiv _ (f.app _ k)) := by
  refine (lift_iff (allMaps B) f).trans ⟨And.left,fun h => ⟨h,?_⟩⟩
  exact fun _ _ _ _ _ => trivial

theorem unrestricted_vertices {K : SSet.{u+1}} (f : K ⟶ unrestricted B) :
    ∀ k : K _⦋0⦌, Vertical (coherentNerveVertexEquiv _ ((f ≫ fullInclusion B).app _ k)) :=
  (unrestricted_iff _).mp ⟨f,rfl,fun _ h => (cancel_mono _).mp h⟩

private theorem exists_wide (B : SSet.{u}) :
    ∃! g : preserving B ⟶ unrestricted B, g ≫ fullInclusion B = forgetToSlice B :=
  (unrestricted_iff _).mpr ((diagram_iff _).mp
    ⟨𝟙 _,Category.id_comp _,fun _ h => (cancel_mono _).mp (h.trans (Category.id_comp _).symm)⟩).1

/-- The same objects with fewer arrows. -/
def wide (B : SSet.{u}) : preserving B ⟶ unrestricted B :=
  (exists_wide B).exists.choose

theorem wide_eq (B : SSet.{u}) : wide B ≫ fullInclusion B = forgetToSlice B :=
  (exists_wide B).exists.choose_spec

instance wide_mono (B : SSet.{u}) : Mono (wide B) where
  right_cancellation {K} f g e := by
    apply (cancel_mono (forgetToSlice B)).mp
    rw [← wide_eq,← Category.assoc,e,Category.assoc]

theorem wide_iff {K : SSet.{u+1}} (f : K ⟶ unrestricted B) :
    (∃! g : K ⟶ preserving B, g ≫ wide B = f) ↔
    ∀ e : Δ[1] ⟶ K, NerveEdgeSatisfies Carries (e ≫ f ≫ fullInclusion B) := by
  have t := diagram_iff (f ≫ fullInclusion B)
  have w := wide_eq B
  unfold forgetToSlice at w
  rw [and_iff_right (unrestricted_vertices f),← w] at t
  simp only [← Category.assoc, cancel_mono] at t
  exact t

section
universe w

private theorem kan_iso {A D : SSet.{w}} [A.KanComplex] (e : A ≅ D) : D.KanComplex := by
  apply (kanComplex_iff_hornFilling D).2
  intro n i f
  obtain ⟨g,hg⟩ := (kanComplex_iff_hornFilling A).1 inferInstance n i (f ≫ e.inv)
  exact ⟨g ≫ e.hom,by rw [← Category.assoc,hg,Category.assoc,Iso.inv_hom_id,Category.comp_id]⟩

private theorem all_kan (A : SSet.{w}) [A.KanComplex] :
    (vertexSpannedSubcomplex (X := A) (fun _ => True)).toSSet.KanComplex := by
  have e : vertexSpannedSubcomplex (X := A) (fun _ => True) = ⊤ := by
    exact top_unique (fun _ _ _ _ => trivial)
  rw [e]
  exact kan_iso (asIso (⊤ : A.Subcomplex).ι).symm
end

theorem unrestricted_hom_kan (P Q : unrestrictedCategory B) :
    (P ⟶[SSet.{u+1}] Q).KanComplex := by
  let p : category B := P
  let q : category B := Q
  have w (a b : category B) : (a.1 ⟶[SSet.{u+1}] b.1).KanComplex := by
    rw [← obj_forgetVertical a,← obj_forgetVertical b]
    let r := forgetVertical a
    let s := forgetVertical b
    have : (All s.cart r.π).KanComplex :=
      (isGreatest_kanSubcomplex_sharpMapOver_natural (bare r.π) s.cart).1
    have : (HomSpace r.cart s.cart).KanComplex := kan_iso (asIso (compare r.cart s.cart)).symm
    change (SSet.uliftFunctor.{u+1,u}.obj (HomSpace r.cart s.cart)).KanComplex
    infer_instance
  let := w p q
  exact all_kan (p.1 ⟶[SSet.{u+1}] q.1)

theorem unrestricted_quasicategory (B : SSet.{u}) : (unrestricted B).Quasicategory :=
  @CategoryTheory.SimplicialNerve.quasicategory
    (ForgetEnrichment SSet.{u+1} (unrestrictedCategory B)) _ _ unrestricted_hom_kan

end RSTT.Grothendieck.HornLifts.Diagrams
