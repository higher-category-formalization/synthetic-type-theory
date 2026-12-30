import TriangulatedModel.ArrowContext

/-! # Universally named maps between decoded small types -/
open CategoryTheory Opposite Limits
open TinyInterval.Derived
open scoped Simplicial

noncomputable section
namespace RSTT.Triangulated

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

open HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
attribute [local instance] kanQuillenModelCategory


namespace Context.Arrows
open Universe
variable {Γ Δ Θ : Cubes.{u+1}} (x y : Γ ⟶ U.{u})

variable (v : (arr x y).Value) (k : Δ ⟶ Γ)

def record : Maps.Data Γ (domain x).total :=
  ⟨x,y,(domain x).projection,(domain x).coord,((domain x).body _ v).val,
    (domain x).square,((domain x).body _ v).2⟩

abbrev classify := (record x y v).code

@[reassoc] theorem classify_src : classify x y v ≫ Maps.src = x :=
  (record x y v).code_src

@[reassoc] theorem classify_tgt : classify x y v ≫ Maps.tgt = y :=
  (record x y v).code_tgt

theorem result_type : output (k ≫ x) (k ≫ y) = rest x y k :=
  congrArg (Family.mk Display.decoding) (rest_name x y k).symm

private theorem encode_eq {Γ : Cubes.{u+1}} (A : Family Γ) (D : Display.{u+1})
    (m n : A.total ⟶ D.V) (h : m = n) :
    A.encode (Family.mk D m) = A.encode (Family.mk D n) := by
  subst n
  rfl

theorem arr_name : (arr (k ≫ x) (k ≫ y)).name = k ≫ (arr x y).name := by
  change (arg x k).encode (output (k ≫ x) (k ≫ y)) = _
  exact (encode_eq (arg x k) Display.decoding.{u} _ _ (rest_name x y k).symm).trans
    (label x y k)

def substituteMap : (arr (k ≫ x) (k ≫ y)).Value :=
  ⟨k ≫ v.val,by
    change (k ≫ v.val) ≫ (arr x y).d.p = _
    rw [Category.assoc,v.2,arr_name]⟩

private theorem body_eq {Γ : Cubes.{u+1}} (A : Family Γ) (D : Display.{u+1})
    (m n : A.total ⟶ D.V) (f : (A.pi (Family.mk D m)).Value)
    (g : (A.pi (Family.mk D n)).Value) (h : m = n) (e : f.val = g.val) :
    (A.body _ f).val = (A.body _ g).val := by
  subst n
  rw [show f = g from Subtype.ext e]

theorem substitute_body :
    ((domain (k ≫ x)).body _ (substituteMap x y v k)).val =
      (domain x).lift k ≫ ((domain x).body _ v).val := by
  refine Eq.trans ?_ (congrArg Subtype.val ((domain x).body_change _ v k))
  exact body_eq (arg x k) Display.decoding ((arg x k).projection ≫ k ≫ y)
    (rest x y k).name (substituteMap x y v k) ((domain x).change _ v k)
    (rest_name x y k).symm rfl

theorem classify_change :
    classify (k ≫ x) (k ≫ y) (substituteMap x y v k) = k ≫ classify x y v := by
  let R := record (k ≫ x) (k ≫ y) (substituteMap x y v k)
  have z : (k ≫ classify x y v) ≫ Maps.ends = R.label := by
    rw [Category.assoc,classify,Maps.Data.code_ends,Maps.Data.label,Limits.prod.comp_lift]
    rfl
  symm
  apply (R.classify_iff _ z).mpr
  refine Eq.trans ?_ (substitute_body x y v k).symm
  have t := (record x y v).beta
  refine Eq.trans ?_ (congrArg ((domain x).lift k ≫ ·) t)
  rw [Maps.result_natural]
  congr 1
  · exact ((domain x).lift_projection_assoc k _).symm
  · exact ((domain x).lift_coord k).symm

end Context.Arrows
end RSTT.Triangulated
