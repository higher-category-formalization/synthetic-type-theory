import HigherToposTheory.Chapter2.OrdinaryNerveRightMapping
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex

/-!
# Components of right mapping spaces in ordinary nerves

Use HCFP's natural identification with the ordinary hom sets. In this
model postcomposition with an edge has a strict representative, determined
on all simplices by its action at vertices.
-/

namespace RSTT.FinLifts.Mapping
open CategoryTheory Limits HigherToposTheory Opposite
open scoped _root_.Simplicial
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C D : Type} [SmallCategory C] [SmallCategory D]
variable (P : C ⥤ D) {X Y Z : C}

abbrev H (X Y : C) := ordinaryNerveRightMappingSpace X Y

/-- Every simplex corresponds to a unique ordinary morphism. -/
def read (X Y : C) (n : SimplexCategoryᵒᵖ) : (H X Y).obj n ≃ (X ⟶ Y) :=
  ((ordinaryNerveRightMappingIso X Y).app n).toEquiv.trans Equiv.ulift

theorem read_map (X Y : C) {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (s : (H X Y).obj m) :
    read X Y n ((H X Y).map θ s) = read X Y m s :=
  congrArg ULift.down (ordinaryNerveRightMappingIso_hom_map X Y θ s)

theorem read_vertex (u : X ⟶ Y) :
    read X Y (op ⦋0⦌) ((ordinaryNerveRightMappingVertexEquiv X Y).symm u) = u := by
  apply (read X Y _).symm.injective
  rw [Equiv.symm_apply_apply]
  exact (ordinaryNerveRightMappingIso_inv_app_zero X Y u).symm

variable (X Y) (f : P.obj X ⟶ P.obj Y)

/-- The union of components over f inside the actual right mapping space. -/
def over : SSet.Subcomplex (H X Y) where
  obj n := { s | P.map (read X Y n s) = f }
  map {m n} θ := by
    intro s hs
    change P.map (read X Y n ((H X Y).map θ s)) = _
    rw [read_map]
    exact hs

/-- Check its defining equation using the actual simplicial map of right
mapping spaces induced by the nerve of P. -/
theorem over_iff {n : SimplexCategoryᵒᵖ} (s : (H X Y).obj n) :
    s ∈ (over P X Y f).obj n ↔
      (ordinaryNerveRightMappingMap P X Y).app n s = (read _ _ n).symm f := by
  have e := ConcreteCategory.congr_hom
    (NatTrans.congr_app (ordinaryNerveRightMappingIso_naturality P X Y) n) s
  rw [SSet.comp_app, SSet.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at e
  have h : read _ _ n ((ordinaryNerveRightMappingMap P X Y).app n s) =
      P.map (read X Y n s) := congrArg ULift.down e
  rw [Equiv.eq_symm_apply,h]
  rfl

abbrev Fiber := (over P X Y f).toSSet

abbrev Arrows := {u : X ⟶ Y // P.map u = f}

/-- The actual subcomplex is isomorphic to the constant space on arrows
over the given map. -/
def decode (n : SimplexCategoryᵒᵖ) :
    (Fiber P X Y f).obj n ≃ Arrows P X Y f :=
  (read X Y n).subtypeEquiv (fun _ => Iff.rfl)

theorem decode_map {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (s : (Fiber P X Y f).obj m) :
    decode P X Y f n ((Fiber P X Y f).map θ s) = decode P X Y f m s :=
  Subtype.ext (read_map X Y θ s.val)

abbrev K (A : Type) : SSet.{0} := (CategoryTheory.Functor.const SimplexCategoryᵒᵖ).obj A

def discrete : Fiber P X Y f ≅ K (Arrows P X Y f) :=
  NatIso.ofComponents (fun n => (decode P X Y f n).toIso)
    (fun θ => ConcreteCategory.hom_ext _ _ (decode_map P X Y f θ))

variable {P X Y f} {g : P.obj Y ⟶ P.obj Z}

/-- Postcomposition on the actual simplicial subcomplexes of the nerves. -/
def post (f : P.obj X ⟶ P.obj Y) (v : Y ⟶ Z) (hv : P.map v = g) :
    Fiber P X Y f ⟶ Fiber P X Z (f ≫ g) :=
  (discrete P X Y f).hom ≫
    (CategoryTheory.Functor.const SimplexCategoryᵒᵖ).map
      (↾fun u : Arrows P X Y f => (⟨u.val ≫ v,by rw [P.map_comp,u.property,hv]⟩ :
        Arrows P X Z (f ≫ g))) ≫
    (discrete P X Z (f ≫ g)).inv

theorem post_app (f : P.obj X ⟶ P.obj Y) (v : Y ⟶ Z) (hv : P.map v = g)
    (n : SimplexCategoryᵒᵖ) (s : (Fiber P X Y f).obj n) :
    (decode P X Z (f ≫ g) n ((post f v hv).app n s)).val =
      (decode P X Y f n s).val ≫ v :=
  congrArg Subtype.val ((decode P X Z (f ≫ g) n).apply_symm_apply
    ⟨(decode P X Y f n s).val ≫ v, by rw [P.map_comp,(decode P X Y f n s).property,hv]⟩)

/-- In these nerves the vertex action fixes the entire map. This also
compares any other model of postcomposition agreeing on the given arrows. -/
theorem determined {T : SSet.{0}} {a b : T ⟶ Fiber P X Y f}
    (h : ∀ s, a.app (op ⦋0⦌) s = b.app (op ⦋0⦌) s) : a = b := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro s
  let θ : n ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ n.unop 0).op
  have eq (c : T ⟶ Fiber P X Y f) :
      decode P X Y f n (c.app n s) = decode P X Y f _ (c.app _ (T.map θ s)) := by
    rw [← decode_map P X Y f θ (c.app n s)]
    exact congrArg _ (ConcreteCategory.congr_hom (c.naturality θ) s).symm
  exact (decode P X Y f n).injective ((eq a).trans
    ((congrArg (decode P X Y f _) (h _)).trans (eq b).symm))

section
variable {I : Type} {T : SSet.{0}} {V : I → SSet.{0}} (π : ∀ i, T ⟶ V i)
  (e : ∀ n, T.obj n ≃ (∀ i, (V i).obj n))
  (he : ∀ n t i, e n t i = (π i).app n t)

include he in
/-- An arbitrary parameter K maps into T precisely by a tuple of maps into
its factors when the proposed product map is a bijection in each degree. -/
def asProduct : IsLimit (Fan.mk T π) := by
  let pair (s : Fan V) : s.pt ⟶ T :=
    { app n := ↾fun x => (e n).symm (fun i => (s.proj i).app n x)
      naturality := by
        intro m n θ
        apply ConcreteCategory.hom_ext
        intro x
        apply (e n).injective
        funext i
        rw [ConcreteCategory.comp_apply,ConcreteCategory.comp_apply]
        change (e n) ((e n).symm _) i = (e n) (T.map θ ((e m).symm _)) i
        rw [Equiv.apply_symm_apply,he]
        have h (t : T.obj m) : (π i).app n (T.map θ t) = (V i).map θ (e m t i) := by
          rw [he]
          exact ConcreteCategory.congr_hom ((π i).naturality θ) t
        rw [h,Equiv.apply_symm_apply]
        exact ConcreteCategory.congr_hom ((s.proj i).naturality θ) x }
  refine Fan.IsLimit.mk _ pair ?_ ?_
  · intro s i
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro x
    change (π i).app n ((e n).symm (fun j => (s.proj j).app n x)) = _
    rw [← he,Equiv.apply_symm_apply]
  · intro s t h
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro x
    apply (e n).injective
    funext i
    change e n (t.app n x) i = e n ((e n).symm _) i
    rw [Equiv.apply_symm_apply,he]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (h i) n) x

end
end
end RSTT.FinLifts.Mapping
