import TriangulatedModel.SmallLifting

/-!
# Small subdiagrams closed under deformation

A piece need not contain the source X. Its intersection with any
other piece containing X is a trivial cofibration into it. This is the
relative version of the small subdiagram argument of
HigherToposTheory.Chapter4.InjectiveFibrancyUniverseLift. The smaller
side of the test remains small even when X is arbitrarily large.
-/

open CategoryTheory Limits MonoidalCategory Opposite
open SSet TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section

namespace RSTT.Triangulated.SmallTest
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
attribute [local instance] kanQuillenModelCategory

variable {X Z : Cubes.{u}} {i : X ⟶ Z} {R : Motion i}

section
open scoped Simplicial

structure Piece (R : Motion i) where
  part (j : Shapeᵒᵖ) : (Z.obj j).Subcomplex
  next {j k} (f : j ⟶ k) {d z} :
    z ∈ (part j).obj d → (Z.map f).app d z ∈ (part k).obj d
  path {j d z} (t : (Δ[1] : SSet.{u}).obj d) :
    z ∈ (part j).obj d → (R.H j).app d (z,t) ∈ (part j).obj d

namespace Piece
variable (P : Piece R)

def diagram : Cubes.{u} where
  obj j := (P.part j).toSSet
  map f :=
    { app d := ↾fun x => ⟨_,P.next f x.2⟩
      naturality d e g := by
        apply ConcreteCategory.hom_ext; intro x
        have e := ConcreteCategory.congr_hom ((Z.map f).naturality g) x.val
        exact Subtype.ext e }
  map_id j := by
    ext d x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (Z.map_id j) d) x.val
  map_comp f g := by
    ext d x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (Z.map_comp f g) d) x.val

def forget : P.diagram ⟶ Z where
  app j := (P.part j).ι
  naturality _ _ _ := rfl

def restrict (j) : P.diagram.obj j ⊗ Δ[1] ⟶ P.diagram.obj j where
  app d := ↾fun x => ⟨_,P.path x.2 x.1.2⟩
  naturality d e f := by
    apply ConcreteCategory.hom_ext; intro x
    have e := ConcreteCategory.congr_hom ((R.H j).naturality f) ⟨x.1.val,x.2⟩
    exact Subtype.ext e

theorem stays {j d z} (hz : z ∈ (P.part j).obj d) :
    (i.app j).app d ((R.r j).app d z) ∈ (P.part j).obj d := by
  change (R.r j ≫ i.app j).app d z ∈ _
  rw [← R.zero]
  exact P.path _ hz

def overlap (Q : Piece R) : Piece R where
  part j := P.part j ⊓ Q.part j
  next f := fun {_ _} h => ⟨P.next f h.1,Q.next f h.2⟩
  path t := fun h => ⟨P.path t h.1,Q.path t h.2⟩

def inclusion (Q : Piece R) : (P.overlap Q).diagram ⟶ P.diagram where
  app j := Subcomplex.homOfLE (show (P.overlap Q).part j ≤ P.part j from inf_le_left)
  naturality _ _ _ := rfl

theorem smallOverlap (Q : Piece R) (h : ∀ j d, Small.{v} ((P.diagram.obj j).obj d))
    (j d) : Small.{v} (((P.overlap Q).diagram.obj j).obj d) := by
  have := h j d
  exact small_of_injective (β := (P.diagram.obj j).obj d)
    (f := ((P.inclusion Q).app j).app d)
    (fun x y e => Subtype.ext (congrArg (fun z : (P.diagram.obj j).obj d => z.val) e))

theorem trivial (Q : Piece R) (base : ∀ j d x, (i.app j).app d x ∈ (Q.part j).obj d) :
    trivialCofibrations Cubes (P.inclusion Q) := by
  change cofibrations Cubes _ ∧ weakEquivalences Cubes _
  rw [(classes _).cof, (classes _).weak]
  constructor
  · intro j
    have (d : SimplexCategoryᵒᵖ) : Mono (((P.inclusion Q).app j).app d) :=
      (mono_iff_injective _).mpr fun x y e =>
        Subtype.ext (congrArg (fun z : (P.diagram.obj j).obj d => z.val) e)
    exact NatTrans.mono_of_mono_app _
  intro j
  let T := P.overlap Q
  let k := R.r j ≫ i.app j
  let back : P.diagram.obj j ⟶ T.diagram.obj j :=
    { app d := ↾fun z => ⟨k.app d z.val,P.stays z.2,base _ _ _⟩
      naturality d e f := by
        apply ConcreteCategory.hom_ext; intro z
        have e := ConcreteCategory.congr_hom (k.naturality f) z.val
        exact Subtype.ext e }
  apply simplicialGeometricWeakEquivalences_of_homotopyInverse
  refine ⟨back,⟨simplicialHomotopyOfCylinder (T.restrict j) ?_ ?_⟩,
    ⟨simplicialHomotopyOfCylinder (P.restrict j) ?_ ?_⟩⟩
  all_goals
    apply SSet.hom_ext; intro d
    apply ConcreteCategory.hom_ext; intro z
    apply Subtype.ext
    first
    | exact ConcreteCategory.congr_hom (NatTrans.congr_app (R.zero j) d) z.val
    | exact ConcreteCategory.congr_hom (NatTrans.congr_app (R.one j) d) z.val

end Piece
end

/-- Codes for the closure of a single simplex only use Type 0. -/
inductive Code (j : Shapeᵒᵖ) (d : SimplexCategoryᵒᵖ) :
    Shapeᵒᵖ → SimplexCategoryᵒᵖ → Type where
  | seed : (Code j d j d)
  | face {k b c} : ((b ⟶ c) → Code j d k b → Code j d k c)
  | map {k l b} : ((k ⟶ l) → Code j d k b → Code j d l b)
  | path {k} {b : SimplexCategoryᵒᵖ} :
      (b.unop ⟶ SimplexCategory.mk 1) → Code j d k b → Code j d k b

variable (R) {j : Shapeᵒᵖ} {d : SimplexCategoryᵒᵖ} (z : (Z.obj j).obj d)

def evaluate : {k : Shapeᵒᵖ} → {b : SimplexCategoryᵒᵖ} → Code j d k b → ((Z.obj k).obj b)
  | _, _, .seed => z
  | k, _, .face f t => (Z.obj k).map f (evaluate t)
  | _, b, .map f t => (Z.map f).app b (evaluate t)
  | k, b, .path a t => (R.H k).app b (evaluate t,stdSimplex.objEquiv.symm a)

def generated : Piece R where
  part k :=
    { obj b := Set.range (evaluate R z (k := k) (b := b))
      map f := by rintro _ ⟨t,rfl⟩; exact ⟨.face f t,rfl⟩ }
  next f := by rintro _ _ ⟨t,rfl⟩; exact ⟨.map f t,rfl⟩
  path a := by
    rintro ⟨t,rfl⟩
    refine ⟨.path (stdSimplex.objEquiv a) t,?_⟩
    rw [evaluate,Equiv.symm_apply_apply]

theorem generated_small (k b) : Small.{v} (((generated R z).diagram.obj k).obj b) :=
  small_of_surjective (f := Set.rangeFactorization (evaluate R z (k := k) (b := b)))
    Set.rangeFactorization_surjective

end RSTT.Triangulated.SmallTest
