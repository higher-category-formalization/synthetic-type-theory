import VerticalSlice.Parameter

/-!
# A representing object for the vertical slice mapping space

The split and HCFP section conventions put the parameter on opposite
sides of the product. The switch below respects both restrictions and
the map to the base.
-/
open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.Split.VerticalSlice
open Transfer Transfer.Double Transfer.Reedy Families
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000


variable {K L : SSet.{u}} {E X A S : Double.{u}} (p : Hom E X) (f : Hom A X)

abbrev stage (X : Double.{u}) := (obj X).obj (op ⦋0⦌)
abbrev probe (K : SSet.{u}) := dataOf (verticalParameter K)

def restrict (i : L ⟶ K) : Hom (probe L) (probe K) :=
  Reedy.raw (Functor.uncurry.map (verticalMap i))

def point (K : SSet.{u}) (S : Double.{u}) : (K ⟶ stage S) ≃ Hom (probe K) S where
  toFun x := extract ((verticalParameterHomEquiv K (obj S)).symm x)
  invFun x := verticalParameterHomEquiv K _ (express x)
  left_inv x := by dsimp only; rw [full,Equiv.apply_symm_apply]
  right_inv x := by dsimp only; rw [Equiv.symm_apply_apply]; rfl

theorem point_natural (i : L ⟶ K) (s : K ⟶ stage S) :
    point L S (i ≫ s) = (point K S s).comp (restrict i) := by
  change extract ((verticalParameterHomEquiv L _).symm (i ≫ s)) = _
  rw [in_param_inv]
  rfl

def turn (K : SSet.{u}) (A : Double.{u}) :
    Hom (dataOf (obj A ⊗ verticalParameter K)) (prod (probe K) A) :=
  pair (Reedy.raw (Functor.uncurry.map (CartesianMonoidalCategory.snd _ _)))
    (extract (CartesianMonoidalCategory.fst _ _))

def unturn (K : SSet.{u}) (A : Double.{u}) :
    Hom (prod (probe K) A) (dataOf (obj A ⊗ verticalParameter K)) :=
  ⟨fun z => (z.2,z.1),fun i j z => by
    have h := (turn K A).nat i j (z.2,z.1)
    exact congrArg (fun q => (q.2,q.1)) h.symm⟩

abbrev Family (K : SSet.{u}) :=
  {g : obj A ⊗ verticalParameter K ⟶ obj E //
    g ≫ map p = CartesianMonoidalCategory.fst (obj A) (verticalParameter K) ≫ map f}

def flip (K : SSet.{u}) : Sec p (f.comp (snd (probe K) A)) ≃ Family p f K where
  toFun s := ⟨express (s.map.comp (turn K A)),by
    ext i j z
    exact Hom.at s.lies (z.2,z.1)⟩
  invFun h := ⟨(extract h.val).comp (unturn K A),
    congrArg (fun k => Hom.comp (extract k) (unturn K A)) h.property⟩
  left_inv _ := rfl
  right_inv h := by apply Subtype.ext; ext i j z; rfl

def read (K : SSet.{u}) :
    (K ⟶ verticalSliceMappingSpace (map p) (map f)) ≃ Sec p (f.comp (snd (probe K) A)) :=
  (verticalSliceMappingSpaceHomEquiv (map p) (map f) K).trans (flip p f K).symm

theorem read_natural (i : L ⟶ K) (s : K ⟶ verticalSliceMappingSpace (map p) (map f)) :
    read p f L (i ≫ s) = (read p f K s).pull (over (restrict i) A) := by
  apply Sec.ext
  exact congrArg (fun g => Hom.comp (extract g) (unturn L A)) (slice_natural (map p) (map f) i s)

variable (r : ∀ W : Double.{u}, Hom W S ≃ Sec p (f.comp (snd W A)))
  (rn : ∀ {W U : Double.{u}} (b : Hom W S) (k : Hom U W),
    r U (b.comp k) = (r W b).pull (over k A))

def evaluate (K : SSet.{u}) :
    (K ⟶ stage S) ≃ (K ⟶ verticalSliceMappingSpace (map p) (map f)) :=
  ((point K S).trans (r (probe K))).trans (read p f K).symm

theorem evaluate_read (K : SSet.{u}) (s : K ⟶ stage S) :
    read p f K (evaluate p f r K s) = r (probe K) (point K S s) :=
  Equiv.apply_symm_apply _ _

include rn in
theorem evaluate_natural (i : L ⟶ K) (s : K ⟶ stage S) :
    evaluate p f r L (i ≫ s) = i ≫ evaluate p f r K s := by
  apply (read p f L).injective
  rw [read_natural,evaluate_read,evaluate_read,point_natural,rn]

def sections (rn : ∀ {W U : Double.{u}} (b : Hom W S) (k : Hom U W),
    r U (b.comp k) = (r W b).pull (over k A)) :
    stage S ≅ verticalSliceMappingSpace (map p) (map f) :=
  representing (evaluate p f r) (evaluate_natural p f r rn)

end
end RSTT.Simplicial.Split.VerticalSlice
