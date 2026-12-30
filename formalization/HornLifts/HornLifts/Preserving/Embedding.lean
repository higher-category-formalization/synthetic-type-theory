import HornLifts.Preserving.VerticalIso

/-! A construction of the non-full subcategory by lifting diagrams, without classification. -/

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

/-- The object and arrow conditions are imposed on the ambient coherent
diagram, whose arrows can be arbitrary maps over the base. -/
def Allowed {K : SSet.{u+1}} (f : K ⟶ simplicialNerveFunctor.obj (ambient B)) : Prop :=
  (∀ k : K _⦋0⦌, Vertical (coherentNerveVertexEquiv _ (f.app _ k))) ∧
    (∀ e : Δ[1] ⟶ K, NerveEdgeSatisfies Carries (e ≫ f))

abbrev slice (B : SSet.{u}) := simplicialNerveFunctor.obj (ambient B)
abbrev preserving (B : SSet.{u}) := simplicialNerveFunctor.obj (category B)
abbrev geometric (B : SSet.{u}) := simplicialNerveFunctor.obj (families B)
abbrev forgetToSlice (B : SSet.{u}) := simplicialNerveFunctor.map (inclusion B)

instance forget_mono (B : SSet.{u}) : Mono (forgetToSlice B) := by
  unfold forgetToSlice inclusion
  rw [← (closed B).simplicialSubcategoryNerveIso_hom_ι]
  infer_instance

section
universe w
variable {L N D T : SSet.{w}}

theorem liftThrough (a : L ≅ N) (i : N ⟶ D) [Mono i] (f : T ⟶ D) :
    (∃! g : T ⟶ L, g ≫ a.hom ≫ i = f) ↔ (∃! g : T ⟶ N, g ≫ i = f) := by
  constructor
  · rintro ⟨g,rfl,_⟩
    refine ⟨g ≫ a.hom, Category.assoc ..,fun y h => (cancel_mono i).mp ?_⟩
    rw [h,Category.assoc]
  · rintro ⟨g,rfl,_⟩
    refine ⟨g ≫ a.inv,by dsimp only; rw [Category.assoc,Iso.inv_hom_id_assoc],fun y h => ?_⟩
    apply (cancel_mono a.hom).mp
    rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]
    exact (cancel_mono i).mp ((Category.assoc ..).trans h)
end

abbrev geometricMap (B : SSet.{u}) := simplicialNerveFunctor.map (enlarge B)

def geometricIso (B : SSet.{u}) : geometric B ≅ preserving B :=
  simplicialNerveFunctor.mapIso (asIso (vertical B))

theorem geometric_inclusion (B : SSet.{u}) :
    (geometricIso B).hom ≫ forgetToSlice B = geometricMap B := by
  change simplicialNerveFunctor.map (vertical B) ≫ simplicialNerveFunctor.map (inclusion B) = _
  rw [← CategoryTheory.Functor.map_comp, vertical_forget]

instance geometric_mono (B : SSet.{u}) : Mono (geometricMap B) := by
  rw [← geometric_inclusion]
  infer_instance

theorem geometric_lift {K : SSet.{u+1}} (f : K ⟶ slice B) :
    (∃! g : K ⟶ geometric B, g ≫ geometricMap B = f) ↔ Allowed f := by
  rw [← geometric_inclusion,liftThrough]
  exact diagram_iff f

/-- Kan mapping spaces before any comparison with straightening. -/
theorem geometric_hom_kan (P Q : families B) : (P ⟶[SSet.{u+1}] Q).KanComplex := by
  let p : Family B := P
  let q : Family B := Q
  have : (Maps p.cart q.cart).KanComplex :=
    (isGreatest_kanSubcomplex_sharpMapOver_natural (natObj p.cart) q.cart).1
  change (SSet.uliftFunctor.{u+1,u}.obj (Maps p.cart q.cart)).KanComplex
  infer_instance

theorem geometric_quasicategory (B : SSet.{u}) : (geometric B).Quasicategory :=
  @CategoryTheory.SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u+1} (families B))
    _ _ geometric_hom_kan

theorem preserving_quasicategory (B : SSet.{u}) : (preserving B).Quasicategory where
  hornFilling' _ _ f h₀ hₙ := by
    let := geometric_quasicategory B
    obtain ⟨g,hg⟩ := Quasicategory.hornFilling h₀ hₙ (f ≫ (geometricIso B).inv)
    exact ⟨g ≫ (geometricIso B).hom, by rw [← Category.assoc, ← hg, Category.assoc,
      Iso.inv_hom_id,Category.comp_id]⟩

end RSTT.Grothendieck.HornLifts.Diagrams
