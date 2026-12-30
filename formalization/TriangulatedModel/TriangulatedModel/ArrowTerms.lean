import TriangulatedModel.ContextUniverse
import TriangulatedModel.MapCode

/-!
# Small function types and the universe of arrows

The split function display between two decoded types represents
maps into the arrow universe over the specified endpoints.
-/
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

abbrev domain := decode (code x)
abbrev output := (domain y).pull (domain x).projection
abbrev arr := (domain x).pi (output x y)

variable (k : Δ ⟶ Γ)

abbrev arg := (domain x).pull k
abbrev rest := (output x y).pull ((domain x).lift k)

theorem label : (arg x k).encode (rest x y k) = k ≫ (arr x y).name :=
  (domain x).encode_pull _ k

theorem rest_name : (rest x y k).name = (arg x k).projection ≫ k ≫ y :=
  (domain x).lift_projection_assoc k y

def asFun (v : ((arr x y).pull k).Value) :
    ((arg x k).pi (rest x y k)).Value :=
  ⟨v.val,v.2.trans (label x y k).symm⟩

def asValue (f : ((arg x k).pi (rest x y k)).Value) :
    ((arr x y).pull k).Value :=
  ⟨f.val,f.2.trans (label x y k)⟩

def read (v : ((arr x y).pull k).Value) : (rest x y k).Value :=
  (arg x k).body _ (asFun x y k v)

def data (v : ((arr x y).pull k).Value) : Maps.Data Δ (arg x k).total :=
  ⟨k ≫ x,k ≫ y,(arg x k).projection,(arg x k).coord,(read x y k v).val,
    (arg x k).square,(read x y k v).2.trans (rest_name x y k)⟩

abbrev name (v : ((arr x y).pull k).Value) := (data x y k v).code

theorem name_ends (v : ((arr x y).pull k).Value) :
    name x y k v ≫ Maps.ends = k ≫ prod.lift x y :=
  (data x y k v).code_ends.trans (Limits.prod.comp_lift _ _ _).symm

theorem valid (z : Δ ⟶ Maps.base.{u}) (h : z ≫ Maps.ends = k ≫ prod.lift x y) :
    (arg x k).coord ≫ generic = ((arg x k).projection ≫ z) ≫ Maps.src := by
  rw [Maps.src,Category.assoc,← Category.assoc z,h,Category.assoc]
  change _ = _ ≫ _ ≫ _ ≫ prod.fst
  rw [prod.lift_fst]
  exact (arg x k).square.w

def evaluation (z : Δ ⟶ Maps.base.{u}) (h : z ≫ Maps.ends = k ≫ prod.lift x y) :
    (rest x y k).Value :=
  ⟨Maps.result (valid x y k z h),by
    change _ ≫ generic = (rest x y k).name
    rw [Maps.result_over,Maps.tgt,Category.assoc,← Category.assoc z,h,Category.assoc]
    change _ ≫ _ ≫ _ ≫ prod.snd = _
    rw [prod.lift_snd,rest_name]⟩

theorem name_iff (v : ((arr x y).pull k).Value)
    (z : Δ ⟶ Maps.base.{u}) (h : z ≫ Maps.ends = k ≫ prod.lift x y) :
    z = name x y k v ↔ evaluation x y k z h = read x y k v := by
  rw [Subtype.ext_iff]
  exact (data x y k v).classify_iff z (h.trans (Limits.prod.comp_lift _ _ _))

def terms : ((arr x y).pull k).Value ≃ {z : Δ ⟶ Maps.base // z ≫ Maps.ends = k ≫ prod.lift x y} where
  toFun v := ⟨name x y k v,name_ends x y k v⟩
  invFun z := asValue _ _ _ ((arg x k).lam _ (evaluation x y k z.val z.2))
  left_inv v := by
    have e := (name_iff x y k v _ (name_ends x y k v)).mp rfl
    dsimp only
    rw [e,read,Family.eta]
    rfl
  right_inv z := by
    apply Subtype.ext
    symm
    apply (name_iff _ _ _ _ z.val z.2).mpr
    exact ((arg x k).beta _ _).symm

end Context.Arrows
end RSTT.Triangulated
