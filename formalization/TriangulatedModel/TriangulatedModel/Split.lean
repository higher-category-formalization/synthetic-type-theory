import TriangulatedModel.Slice
/-!
# Retractions in a slice

For an arrow i from p to q over B we represent the choices of a
retraction after arbitrary change of base. The representing object is
the equalizer of restriction along i and the constant identity map.
Its points can have higher homotopies.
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

namespace Universe.Split

variable {B : Cubes.{u}} (p q x : Over B)

abbrev product : Over B ⥤ Over B := Over.pullback p.hom ⋙ Over.map p.hom
abbrev power : Over B ⥤ Over B := Over.pullback p.hom ⋙ (Over.pullback p.hom).rightAdjoint

def adj : product p ⊣ power p :=
  (Adjunction.ofIsLeftAdjoint (Over.pullback p.hom)).comp (Over.mapPullbackAdj p.hom)

def snd : (product p).obj x ⟶ p := Over.homMk (pullback.snd x.hom p.hom) rfl

def fst : (product p).obj x ⟶ x :=
  Over.homMk (pullback.fst x.hom p.hom) pullback.condition

variable {p q} (i : p ⟶ q)

def act : product p ⟶ product q where
  app x := Over.homMk (pullback.lift (pullback.fst x.hom p.hom)
    (pullback.snd x.hom p.hom ≫ i.left)
    (by rw [Category.assoc, Over.w, pullback.condition])) (by
      change _ ≫ pullback.snd _ _ ≫ q.hom = pullback.snd x.hom p.hom ≫ p.hom
      rw [← Category.assoc, pullback.lift_snd, Category.assoc, Over.w])
  naturality := by
    intro x y f
    apply Over.OverMorphism.ext
    apply pullback.hom_ext <;> simp [product]

theorem act_snd : (act i).app x ≫ snd q x = snd p x ≫ i := by
  apply Over.OverMorphism.ext
  exact pullback.lift_snd _ _ _

abbrev maps (q p : Over B) := (power q).obj p

def ev (q p : Over B) : (product q).obj (maps q p) ⟶ p := (adj q).counit.app p

def pre : maps q p ⟶ maps p p :=
  (adj p).homEquiv _ _ ((act i).app _ ≫ ev q p)

def identity (q p : Over B) : maps q p ⟶ maps p p :=
  (adj p).homEquiv _ _ (snd p (maps q p))

abbrev object := equalizer (pre i) (identity q p)
abbrev forget : object i ⟶ maps q p := equalizer.ι _ _

theorem pre_iff (t : x ⟶ maps q p) :
    t ≫ pre i = t ≫ identity q p ↔
      (act i).app x ≫ ((adj q).homEquiv x p).symm t = snd p x := by
  rw [← ((adj p).homEquiv x p).symm.injective.eq_iff]
  rw [pre, identity, ← Adjunction.homEquiv_naturality_left,
    ← Adjunction.homEquiv_naturality_left, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    ← Category.assoc, (act i).naturality, Category.assoc, Adjunction.homEquiv_counit]
  have h : (product p).map t ≫ snd p (maps q p) = snd p x := by
    apply Over.OverMorphism.ext
    exact pullback.lift_snd _ _ _
  rw [h]
  rfl

def pack (g : (product q).obj x ⟶ p) (e : (act i).app x ≫ g = snd p x) :
    x ⟶ object i :=
  equalizer.lift ((adj q).homEquiv x p g)
    ((pre_iff x i _).mpr (by rw [Equiv.symm_apply_apply, e]))

def unpack (u : x ⟶ object i) : (product q).obj x ⟶ p :=
  ((adj q).homEquiv x p).symm (u ≫ forget i)

theorem section_eq (u : x ⟶ object i) :
    (act i).app x ≫ unpack x i u = snd p x :=
  (pre_iff x i _).mp (by rw [Category.assoc, Category.assoc, forget, equalizer.condition])

theorem unpack_pack (g : (product q).obj x ⟶ p) (e : (act i).app x ≫ g = snd p x) :
    unpack x i (pack x i g e) = g := by
  rw [unpack, pack, forget, equalizer.lift_ι, Equiv.symm_apply_apply]

theorem natural {x y : Over B} (f : x ⟶ y) (u : y ⟶ object i) :
    unpack x i (f ≫ u) = (product q).map f ≫ unpack y i u := by
  rw [unpack, unpack, Category.assoc, Adjunction.homEquiv_naturality_left_symm]

theorem ext {u v : x ⟶ object i} (h : unpack x i u = unpack x i v) : u = v :=
  (cancel_mono (forget i)).mp (((adj q).homEquiv x p).symm.injective h)

end Universe.Split
end RSTT.Triangulated
