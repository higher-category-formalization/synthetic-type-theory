import Mathlib.CategoryTheory.Grothendieck
import HigherToposTheory.Chapter3.RelativeNerve

/-!
# Transporting strings in the Grothendieck construction

Each prefix of a string in the total category gives a string in the fiber
over its last vertex. This keeps track of transport along all composites.
-/

namespace RSTT.OperadGeometry

open CategoryTheory Opposite HigherToposTheory HigherToposTheory.RelativeNerve
open scoped _root_.Simplicial
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

universe u
variable {C : Type u} [SmallCategory C] {F : C ⥤ Cat.{u,u}}

namespace Prefix

variable {x y z : Grothendieck F} {c d : C}

/-- Push a map forward to the common target of a commuting triangle. -/
def post (f : x ⟶ y) (a : x.base ⟶ c) (b : y.base ⟶ c) (h : a = f.base ≫ b) :
    (F.map a).toFunctor.obj x.fiber ⟶ (F.map b).toFunctor.obj y.fiber :=
  eqToHom (by rw [h, F.map_comp]; rfl) ≫ (F.map b).toFunctor.map f.fiber

@[simp]
theorem post_id (a : x.base ⟶ c) (h) :
    post (𝟙 x) a a h = 𝟙 _ := by
  simp [post, eqToHom_map]

theorem post_comp (f : x ⟶ y) (g : y ⟶ z)
    (a : x.base ⟶ c) (b : y.base ⟶ c) (r : z.base ⟶ c) (h₁ h₂ h₃) :
    post (f ≫ g) a r h₁ = post f a b h₂ ≫ post g b r h₃ := by
  subst b
  have e := Functor.congr_hom
    (congrArg Cat.Hom.toFunctor (F.map_comp g.base r)) f.fiber
  simp [post, eqToHom_map, e]

/-- Postcomposition of the base legs agrees with functorial transport. -/
theorem post_more (f : x ⟶ y) (a : x.base ⟶ c) (b : y.base ⟶ c) (r : c ⟶ d)
    (a' : x.base ⟶ d) (b' : y.base ⟶ d)
    (ha : a' = a ≫ r) (hb : b' = b ≫ r) (h h') :
    post f a' b' h' =
      eqToHom (by rw [ha, F.map_comp]; rfl) ≫ (F.map r).toFunctor.map (post f a b h) ≫
        eqToHom (by rw [hb, F.map_comp]; rfl) := by
  subst b'
  have e := Functor.congr_hom (congrArg Cat.Hom.toFunctor (F.map_comp b r)) f.fiber
  simp [post, eqToHom_map, e]

variable {n : ℕ} (X : ComposableArrows (Grothendieck F) n)

/-- Include the initial segment ending in `j`. -/
def inc (j : Fin (n + 1)) (i : Fin (j.val + 1)) : Fin (n + 1) :=
  i.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt))

def leg (j : Fin (n + 1)) (i : Fin (j.val + 1)) :
    (X.obj (inc j i)).base ⟶ (X.obj j).base :=
  (X.map (homOfLE (show inc j i ≤ j from Nat.le_of_lt_succ i.isLt))).base

theorem leg_step (j : Fin (n + 1)) {i k : Fin (j.val + 1)} (f : i ⟶ k) :
    leg X j i = (X.map (homOfLE (show inc j i ≤ inc j k from leOfHom f))).base ≫ leg X j k := by
  unfold leg
  rw [← Grothendieck.comp_base, ← X.map_comp]
  rfl

def chain (j : Fin (n + 1)) : ComposableArrows (F.obj (X.obj j).base) j.val where
  obj i := (F.map (leg X j i)).toFunctor.obj (X.obj (inc j i)).fiber
  map {i k} f := post (X.map (homOfLE (show inc j i ≤ inc j k from leOfHom f)))
    (leg X j i) (leg X j k) (leg_step X j f)
  map_id i := by
    change post (X.map (𝟙 (inc j i))) _ _ _ = _
    generalize_proofs h
    revert h
    rw [X.map_id]
    intro h
    apply post_id
  map_comp {i k m} f g := by
    let u : inc j i ⟶ inc j k := homOfLE (leOfHom f)
    let v : inc j k ⟶ inc j m := homOfLE (leOfHom g)
    change post (X.map (u ≫ v)) _ _ _ = _
    generalize_proofs h
    revert h
    rw [X.map_comp]
    intro h
    apply post_comp

theorem cross {i j : Fin (n + 1)} (h : i ≤ j) (k : Fin (i.val + 1)) :
    leg X j (k.castLE (Nat.succ_le_succ (show i.val ≤ j.val from h))) =
      leg X i k ≫ (X.map (homOfLE h)).base := by
  unfold leg
  erw [← Grothendieck.comp_base, ← X.map_comp]
  rfl

/-- Push a shorter prefix into a later fiber. -/
theorem compatible {i j : Fin (n + 1)} (h : i ≤ j) :
    (SimplexCategory.toCat.map (prefixInclusion (show i.val ≤ j.val from h))).toFunctor ⋙
      chain X j = chain X i ⋙ (F.map (X.map (homOfLE h)).base).toFunctor := by
  refine CategoryTheory.Functor.ext (fun k => ?_) ?_
  · change (F.map (leg X j (k.castLE (Nat.succ_le_succ (show i.val ≤ j.val from h))))).toFunctor.obj
      (X.obj (inc i k)).fiber = _
    rw [cross X h, F.map_comp]
    rfl
  · intro k l f
    exact post_more _ _ _ _ _ _ (cross X h k) (cross X h l) (leg_step X i f)
      (leg_step X j (homOfLE (show k.castLE (Nat.succ_le_succ (show i.val ≤ j.val from h)) ≤
        l.castLE (Nat.succ_le_succ (show i.val ≤ j.val from h)) from leOfHom f)))

end Prefix

variable {n : ℕ}

/-- Prefix presentation of a string of composable arrows in the total category. -/
def encode (X : ComposableArrows (Grothendieck F) n) :
    RelativeNerve.Simplex (F ⋙ nerveFunctor) n where
  base := X ⋙ Grothendieck.forget F
  value j := SSet.yonedaEquiv.symm (Prefix.chain X j)
  compatible {i j} h := by
    apply SSet.yonedaEquiv.injective
    rw [← SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    exact Prefix.compatible X h

theorem encode_restrict {d e : SimplexCategory} (a : d ⟶ e)
    (X : ComposableArrows (Grothendieck F) e.len) :
    encode ((SimplexCategory.toCat.map a).toFunctor ⋙ X) = (encode X).restrict a := by
  refine RelativeNerve.Simplex.ext_value rfl fun j => heq_of_eq ?_
  dsimp only [RelativeNerve.Simplex.restrict, encode]
  apply SSet.yonedaEquiv.injective
  erw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]

end
end RSTT.OperadGeometry
