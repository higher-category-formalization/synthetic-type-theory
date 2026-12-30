import HAComparison.Operads
import FinLifts.Splitting
import HigherAlgebra.Quasicategory.NerveMappingSpaceProduct

/-! # Compare HA operation spaces with the original simplicial decomposition

The mapping spaces in the two libraries use different presentations.
Read an HA simplex by evaluating at a vertex and identifying the resulting
edge of the nerve. This works in every degree and preserves the actual
postcomposition maps, including lifts with nonzero decorations.
-/

open CategoryTheory Limits Opposite HigherAlgebra.Quasicategory
open LeanFormalizations.Quasicategories (rightMappingSpaceVertexEquiv
  rightMappingSpacePostcompose_triangle)
open scoped Simplicial

namespace RSTT.HAComparison.Operations

open Simplicial.Transfer.FinStar FinLifts

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 140000

variable {q : Prop} {A : Type} [AddCommGroup A]
variable (X Y : ListObj q A) (f : Based X.arity Y.arity)

/-- The actual simplicial set used by HA's Segal mapping-space predicate. -/
abbrev space : SSet.{0} :=
  (mappingSpaceOver (projection q A) (nerveEquiv.symm X) (nerveEquiv.symm Y) (encode f)).toSSet

theorem edge_iff (e : (nerve (ListObj q A)).Edge (nerveEquiv.symm X) (nerveEquiv.symm Y)) :
    EdgeOver (projection q A) e (encode f) ↔ (nerve.homEquiv e).base = f := by
  obtain ⟨u, rfl⟩ := nerve.edgeMk_surjective e
  rw [nerve.homEquiv_edgeMk]
  exact edgeOver_nerveMap_iff.trans (homLift_iff u f)

def vertex : (space X Y f).obj (op ⦋0⦌) ≃ Projections.Ops X Y f := by
  let E : _ ≃ (X ⟶ Y) :=
    (rightMappingSpaceVertexEquiv (X := nerve (ListObj q A)) (nerveEquiv.symm X)
      (nerveEquiv.symm Y)).trans (nerve.homEquiv (C := ListObj q A)
        (x := nerveEquiv.symm X) (y := nerveEquiv.symm Y))
  refine E.subtypeEquiv ?_
  intro s
  exact mem_mappingSpaceOver_zero.trans (edge_iff X Y f _)

theorem map_eq {m n : SimplexCategoryᵒᵖ} (g h : m ⟶ n) (s : (space X Y f).obj m) :
    (space X Y f).map g s = (space X Y f).map h s :=
  Subtype.ext (rightMappingSpace_nerve_map_eq g h s.val)

def atVertex (n : SimplexCategoryᵒᵖ) :
    (space X Y f).obj n ≃ (space X Y f).obj (op ⦋0⦌) where
  toFun := (space X Y f).map (SimplexCategory.const ⦋0⦌ n.unop 0).op
  invFun := (space X Y f).map (SimplexCategory.const n.unop ⦋0⦌ 0).op
  left_inv s := by
    rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp]
    exact (map_eq X Y f _ (𝟙 _) s).trans (by simp)
  right_inv s := by
    rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp]
    exact (map_eq X Y f _ (𝟙 _) s).trans (by simp)

/-- Decode any simplex as a decorated operation. -/
def read (n : SimplexCategoryᵒᵖ) : (space X Y f).obj n ≃ Projections.Ops X Y f :=
  (atVertex X Y f n).trans (vertex X Y f)

theorem read_map {m n : SimplexCategoryᵒᵖ} (g : m ⟶ n) (s : (space X Y f).obj m) :
    read X Y f n ((space X Y f).map g s) = read X Y f m s := by
  apply (vertex X Y f).injective.eq_iff.mpr
  change (space X Y f).map _ ((space X Y f).map g s) = (space X Y f).map _ s
  rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp]
  exact map_eq X Y f _ _ s

/-- A strict simplicial isomorphism, also for empty operation spaces. -/
def comparison : space X Y f ≅ Projections.Space X Y f :=
  NatIso.ofComponents (fun n => (read X Y f n).toIso)
    (fun g => ConcreteCategory.hom_ext _ _ (read_map X Y f g)) ≪≫
    (Mapping.discrete (FinLifts.forget q A) X Y f).symm

theorem comparison_read (n : SimplexCategoryᵒᵖ) (s : (space X Y f).obj n) :
    Mapping.decode (FinLifts.forget q A) X Y f n ((comparison X Y f).hom.app n s) =
      read X Y f n s :=
  (Mapping.decode (FinLifts.forget q A) X Y f n).apply_symm_apply _

variable {Y} (L : Projections Y)

abbrev part (i : Fin Y.arity) :=
  space X (L.target i) (f.seq (ClassifyingDiagram.FinGeometry.projection i))

/-- Postcompose using HA's actual composition triangle. The change of base
for the output composite uses functoriality and the identification with ρ. -/
def project (i : Fin Y.arity) : space X Y f ⟶ part X f L i :=
  mappingSpaceOverPostcompose (p := projection q A) (f := encode f)
    (g := HigherAlgebra.FinitePointed.ρ (ar Y.arity) ⟨i⟩)
    (nerveEquiv.symm X) (nerve.edgeMk (L.leg i))
    (edgeOver_nerveMap_iff.mpr (strong_projection L ⟨i⟩).toIsHomLift)
    (by rw [encode_seq, encode_projection])

theorem read_project (n : SimplexCategoryᵒᵖ) (s : (space X Y f).obj n) (i : Fin Y.arity) :
    read X (L.target i) _ n ((project X f L i).app n s) =
      L.split X f (read X Y f n s) i := by
  apply Subtype.ext
  let θ : n ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ n.unop 0).op
  have w : atVertex X (L.target i) _ n ((project X f L i).app n s) =
      (project X f L i).app _ (atVertex X Y f n s) :=
    (ConcreteCategory.congr_hom ((project X f L i).naturality θ) s).symm
  simp only [read, Equiv.trans_apply, w]
  have h := nerve.homEquiv_comp (rightMappingSpacePostcompose_triangle (nerveEquiv.symm X)
    (nerve.edgeMk (L.leg i)) (atVertex X Y f n s).val)
  rw [nerve.homEquiv_edgeMk] at h
  exact h.symm

/-- The old and new projection maps agree after the comparison isomorphisms. -/
theorem comparison_project (i : Fin Y.arity) :
    (comparison X Y f).hom ≫ L.project X f i =
      project X f L i ≫ (comparison X (L.target i) _).hom := by
  apply Mapping.determined
  intro s
  apply (Mapping.decode (FinLifts.forget q A) X (L.target i)
    (f.seq (ClassifyingDiagram.FinGeometry.projection i)) _).injective
  rw [SSet.comp_app, SSet.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    L.project_app, comparison_read, comparison_read, read_project]

/-- HA's actual projections are a product cone in simplicial sets. -/
def limit : IsLimit (Fan.mk (space X Y f) (project X f L)) :=
  Mapping.asProduct (project X f L) (fun n => (read X Y f n).trans
    ((L.operations X f).trans (Equiv.piCongrRight fun i =>
      (read X (L.target i) (f.seq (ClassifyingDiagram.FinGeometry.projection i)) n).symm)))
    (fun n s i => by
      apply (read X (L.target i) _ n).injective
      rw [read_project]
      exact (read X (L.target i) _ n).apply_symm_apply _)

def decomposition : space X Y f ≅ ∏ᶜ part X f L :=
  IsLimit.conePointUniqueUpToIso (limit X f L)
    (Limits.limit.isLimit (Discrete.functor (part X f L)))

private theorem factor {I : Type} {T : SSet.{0}} {V : I → SSet.{0}}
    (π : ∀ i, T ⟶ V i) (h : IsLimit (Fan.mk T π)) (i : I) :
    (IsLimit.conePointUniqueUpToIso h (Limits.limit.isLimit (Discrete.functor V))).hom ≫
      Pi.π V i = π i :=
  IsLimit.conePointUniqueUpToIso_hom_comp h (Limits.limit.isLimit (Discrete.functor V)) ⟨i⟩

theorem decomposition_π (i : Fin Y.arity) :
    (decomposition X f L).hom ≫ Pi.π (part X f L) i = project X f L i :=
  factor (project X f L) (limit X f L) i

end
end RSTT.HAComparison.Operations
