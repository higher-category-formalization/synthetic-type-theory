import DiagramTransport.Motion
import HigherToposTheory.Chapter5.PrintedYonedaSections

/-! Cylinders of diagrams and sections of the classifier's arrow family. -/
open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial
namespace RSTT.Simplicial.DiagramTransport
open SpaceBridge Transfer Transfer.Reedy DirectedUniverse
open Transfer.Double Families Split
noncomputable section
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4500
open SpaceBridge.Transport
namespace Cyl
open CartesianMonoidalCategory MonoidalClosed
variable {B C K L : SSet.{u}} {x y : C _⦋0⦌}

theorem ext {f g : K ⟶ cylinderMappingFiber x y}
    (e : cylinderFamilyPrism f = cylinderFamilyPrism g) : f = g := by
  apply (cylinderMappingFiberHomEquiv x y).injective
  apply Subtype.ext
  exact (cancel_epi (β_ K _).hom).mp e

theorem exists_of_prism (f : K ⊗ Δ[1] ⟶ C)
    (e : SSet.ι₀ ≫ f = SSet.const x) (d : SSet.ι₁ ≫ f = SSet.const y) :
    ∃ s : K ⟶ cylinderMappingFiber x y, cylinderFamilyPrism s = f := by
  let g := (β_ K (Δ[1] : SSet)).inv ≫ f
  have h : leftCylinderEndpoint 0 K ≫ g = SSet.const x ∧
      leftCylinderEndpoint 1 K ≫ g = SSet.const y := ⟨e,d⟩
  refine ⟨(cylinderMappingFiberHomEquiv _ _).symm ⟨g,h⟩,?_⟩
  rw [cylinderFamilyPrism,Equiv.apply_symm_apply]
  exact Iso.hom_inv_id_assoc _ _

abbrev vert (F : B ⟶ C) := B.functionSpaceVertexEquiv C F
abbrev space (F G : B ⟶ C) := cylinderMappingFiber (vert F) (vert G)
variable {F G : B ⟶ C}

def eval (s : K ⟶ space F G) : (B ⊗ K) ⊗ Δ[1] ⟶ C :=
  (α_ _ _ _).hom ≫ MonoidalClosed.uncurry (cylinderFamilyPrism s)

theorem zero (s : K ⟶ space F G) :
    SSet.ι₀ ≫ eval s = CartesianMonoidalCategory.fst _ _ ≫ F := by
  change B ◁ SSet.ι₀ ≫ MonoidalClosed.uncurry (cylinderFamilyPrism s) = _
  rw [← MonoidalClosed.uncurry_natural_left,cylinderFamilyPrism_zero]
  simpa only [functionSpaceDiagramPoint,SSet.yonedaEquiv_symm_zero,SSet.comp_const] using
    uncurry_functionSpaceDiagramPoint F K

theorem one (s : K ⟶ space F G) :
    SSet.ι₁ ≫ eval s = CartesianMonoidalCategory.fst _ _ ≫ G := by
  change B ◁ SSet.ι₁ ≫ MonoidalClosed.uncurry (cylinderFamilyPrism s) = _
  rw [← MonoidalClosed.uncurry_natural_left,cylinderFamilyPrism_one]
  simpa only [functionSpaceDiagramPoint,SSet.yonedaEquiv_symm_zero,SSet.comp_const] using
    uncurry_functionSpaceDiagramPoint G K

theorem pre (i : L ⟶ K) (s : K ⟶ space F G) :
    eval (i ≫ s) = (B ◁ i) ▷ Δ[1] ≫ eval s := by
  rw [eval, cylinderFamilyPrism_precomp,MonoidalClosed.uncurry_natural_left]
  rfl

theorem inj {f g : K ⟶ space F G} (h : eval f = eval g) : f = g :=
  ext (MonoidalClosed.uncurry_injective ((cancel_epi (α_ B K _).hom).mp h))

theorem surj (f : (B ⊗ K) ⊗ Δ[1] ⟶ C)
    (h : SSet.ι₀ ≫ f = CartesianMonoidalCategory.fst _ _ ≫ F)
    (e : SSet.ι₁ ≫ f = CartesianMonoidalCategory.fst _ _ ≫ G) :
    ∃ s : K ⟶ space F G, eval s = f := by
  let g := MonoidalClosed.curry ((α_ B K Δ[1]).inv ≫ f)
  have a : SSet.ι₀ ≫ g = SSet.const (vert F) := by
    apply MonoidalClosed.uncurry_injective
    unfold g
    rw [MonoidalClosed.uncurry_natural_left,MonoidalClosed.uncurry_curry]
    exact h.trans (by simpa only [functionSpaceDiagramPoint,SSet.yonedaEquiv_symm_zero,
      SSet.comp_const] using (uncurry_functionSpaceDiagramPoint F K).symm)
  have b : SSet.ι₁ ≫ g = SSet.const (vert G) := by
    apply MonoidalClosed.uncurry_injective
    unfold g
    rw [MonoidalClosed.uncurry_natural_left,MonoidalClosed.uncurry_curry]
    exact e.trans (by simpa only [functionSpaceDiagramPoint,SSet.yonedaEquiv_symm_zero,
      SSet.comp_const] using (uncurry_functionSpaceDiagramPoint G K).symm)
  obtain ⟨s,hs⟩ := exists_of_prism g a b
  refine ⟨s,?_⟩
  rw [eval,hs]
  unfold g
  rw [MonoidalClosed.uncurry_curry,Iso.hom_inv_id_assoc]

end Cyl

namespace Real
open SpaceBridge.Transport
variable {B K L : SSet.{u+1}} (a b : Hom (context B) Spaces.{u})

def line (s : K ⟶ arrows a b) : Hom (context (B ⊗ K)) Action.arrows :=
  (liftRow (Sections.run s)).choose

theorem line_row (s : K ⟶ arrows a b) :
    row (line a b s) = Sections.run s := (liftRow (Sections.run s)).choose_spec

theorem line_ends (s : K ⟶ arrows a b) :
    Action.endpoints.comp (line a b s) = atBase (Families.pair a b) K := by
  apply Transport.faithful
  exact (congrArg (· ≫ rowZero.map (map Action.endpoints)) (line_row a b s)).trans (Sections.over s)

def path (s : K ⟶ arrows a b) := prism (Double.uncurry (line a b s))

theorem path_pre (i : L ⟶ K) (s : K ⟶ arrows a b) :
    path a b (i ≫ s) = (B ◁ i) ▷ Δ[1] ≫ path a b s := by
  have e : line a b (i ≫ s) = (line a b s).comp (lift i) := by
    apply Transport.faithful
    rw [line_row,Sections.pre,← line_row]
    rfl
  rw [path,e]
  rfl

theorem path_inj {s t : K ⟶ arrows a b} (e : path a b s = path a b t) : s = t := by
  apply Sections.ext
  rw [← line_row,← line_row]
  suffices h : Double.uncurry (line a b s) = Double.uncurry (line a b t) by
    simpa only [Double.curry_uncurry] using congrArg (fun k => row (Double.curry k)) h
  let i : Hom (context ((B ⊗ K) ⊗ Δ[1])) ((context (B ⊗ K)).prod Geometric.intervalObject) :=
    ⟨fun z => (z.1,Reedy.decode z.2),fun _ _ _ => rfl⟩
  have eq : (Double.uncurry (line a b s)).comp i =
      (Double.uncurry (line a b t)).comp i := Transport.faithful e
  apply Hom.ext
  intro m n z
  have h := Hom.at (n := n) eq (z.1,Reedy.encode z.2)
  change @(Double.uncurry (line a b s)).app m n (z.1,Reedy.decode (Reedy.encode z.2)) =
    @(Double.uncurry (line a b t)).app m n (z.1,Reedy.decode (Reedy.encode z.2)) at h
  exact h

theorem path_surj (f : (B ⊗ K) ⊗ Δ[1] ⟶ codes.{u})
    (h : SSet.ι₀ ≫ f = CartesianMonoidalCategory.fst _ _ ≫ row a)
    (e : SSet.ι₁ ≫ f = CartesianMonoidalCategory.fst _ _ ≫ row b) :
    ∃ s : K ⟶ arrows a b, path a b s = f := by
  obtain ⟨x,rfl⟩ := liftPrism f
  have he : row x ≫ rowZero.map (map Action.endpoints) = CartesianMonoidalCategory.fst _ _ ≫ target a b := by
    have h0 : Action.start.comp x = atBase a K := Transport.faithful h
    have h1 : Action.finish.comp x = atBase b K := Transport.faithful e
    have g : Action.endpoints.comp x = atBase (Families.pair a b) K :=
      Hom.ext fun z => Prod.ext (Hom.at h0 z) (Hom.at h1 z)
    exact congrArg row g
  let s : K ⟶ arrows a b := (sectionSpaceHomEquiv _ _ _).symm ⟨row x,he⟩
  have l : line a b s = x := by
    apply Transport.faithful
    rw [line_row,Sections.run]
    unfold s
    rw [Equiv.apply_symm_apply]
  exact ⟨s,congrArg (fun y => prism (Double.uncurry y)) l⟩

abbrev cylinder := Cyl.space (row a) (row b)

theorem universal : ∃ s : arrows a b ⟶ cylinder a b,
    Cyl.eval s = path a b (𝟙 _) := by
  apply Cyl.surj
  · exact congrArg (fun d => row ((Families.fst _ _).comp d)) (line_ends a b _)
  · exact congrArg (fun d => row ((Families.snd _ _).comp d)) (line_ends a b _)

def cylinders : cylinder a b ≅ arrows a b :=
  let s := 𝟙 (cylinder a b)
  let h := path_surj a b _ (Cyl.zero s) (Cyl.one s)
  let e := universal a b
  { hom := h.choose
    inv := e.choose
    hom_inv_id := Cyl.inj (by
      rw [Cyl.pre,e.choose_spec,← path_pre,Category.comp_id,h.choose_spec])
    inv_hom_id := path_inj a b (by
      rw [path_pre,h.choose_spec,← Cyl.pre]
      exact (congrArg Cyl.eval (Category.comp_id _)).trans e.choose_spec) }

theorem cylinders_path (s : K ⟶ cylinder a b) :
    path a b (s ≫ (cylinders a b).hom) = Cyl.eval s := by
  have h : path a b (cylinders a b).hom = Cyl.eval (𝟙 _) :=
    (path_surj a b _ (Cyl.zero (𝟙 _)) (Cyl.one (𝟙 _))).choose_spec
  rw [path_pre,h,← Cyl.pre,Category.comp_id]

end Real

end
end RSTT.Simplicial.DiagramTransport
