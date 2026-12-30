import TriangulatedModel.MappingGlue

/-!
# The cubical sieve of non-surjective maps to a chain

Each map from a shape to a chain factors through its linearly
ordered image. Restricting its domain induces a map of image
chains. These give the coherence needed to evaluate a matching
family at a non-surjective cubical map.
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


open LeanFormalizations.CompleteSegalSpaces
open MonoidalCategory

namespace Chain
attribute [local semireducible] SimplexCategory.Hom

variable {n : ℕ} {P Q : Shape}

abbrev simplex (n : ℕ) := Shape.chain ⦋n⦌
abbrev Map (P : Shape) (n : ℕ) := P.points →o Fin (n + 1)

abbrev Miss (P : Shape) (n : ℕ) := {f : Map P n // ¬Function.Surjective f}

def pull (f : Miss P n) (k : Q ⟶ P) : Miss Q n :=
  ⟨f.val.comp k, fun h => f.property (fun y => by
    obtain ⟨x,e⟩ := h y
    exact ⟨(show Q.points →o P.points from k) x,e⟩)⟩

def sieve (n : ℕ) : Cubes.{u} where
  obj P := (Functor.const _).obj (ULift.{u} (Miss P.unop n))
  map k := { app := fun _ => ↾fun f => ⟨pull f.down k.unop⟩,naturality := by intros; rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

def inclusion (n : ℕ) : sieve.{u} n ⟶ represent (simplex n) where
  app _ := { app := fun _ => ↾fun f => ⟨f.down.val⟩,naturality := by intros; rfl }
  naturality := by intros; rfl

instance (n : ℕ) : Mono (inclusion.{u} n) := by
  rw [NatTrans.mono_iff_mono_app]
  intro j
  rw [NatTrans.mono_iff_mono_app]
  intro d
  rw [mono_iff_injective]
  exact fun _ _ e => ULift.ext (Subtype.ext (congrArg ULift.down e))

structure Image (f : Miss P n) where
  m : ℕ
  factor : Map P m
  face : Fin (m+1) ↪o Fin (n+1)
  surj : Function.Surjective factor
  eq (x) : face (factor x) = f.val x

def image (f : Miss P n) : Image f := by
  classical
  let S := Set.range f.val
  have : Nonempty S := ⟨f.val (Interval.origin P),Set.mem_range_self _⟩
  let _ : Fintype S := Fintype.ofFinite _
  have h := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := S)).ne'
  let m := h.choose
  have e : Fintype.card S = m+1 := h.choose_spec
  let t := Fintype.orderIsoFinOfCardEq S e
  let q : Map P m := ⟨fun x => t.symm ⟨f.val x,Set.mem_range_self _⟩,
    fun _ _ h => t.symm.monotone (f.val.monotone h)⟩
  refine ⟨m,q,t.toOrderEmbedding.trans (OrderEmbedding.subtype _),?_,?_⟩
  · intro i
    obtain ⟨x,hx⟩ := (t i).property
    exact ⟨x,(t.symm_apply_eq).mpr (Subtype.ext hx)⟩
  · intro x
    exact congrArg Subtype.val (t.apply_symm_apply ⟨f.val x,Set.mem_range_self _⟩)

namespace Image
variable {f : Miss P n} (z : Image f) {k : Q ⟶ P} (y : Image (pull f k))

def faceHom : ⦋z.m⦌ ⟶ ⦋n⦌ := SimplexCategory.mkHom ⟨z.face,z.face.monotone⟩

def boundary : (∂Δ[n] : SSet.{u}).obj (op ⦋z.m⦌) :=
  ⟨SSet.stdSimplex.objEquiv.symm z.faceHom,fun h => f.property (fun i => by
    obtain ⟨j,e⟩ := h i
    obtain ⟨x,rfl⟩ := z.surj j
    exact ⟨x,(z.eq x).symm.trans e⟩)⟩

theorem refine_image (k : Q ⟶ P) (y : Image (pull f k)) :
    ∃ t : ⦋y.m⦌ ⟶ ⦋z.m⦌, t ≫ z.faceHom = y.faceHom ∧
      (show Q ⟶ simplex y.m from y.factor) ≫ Shape.incl.map t = (show Q ⟶ simplex z.m from k ≫ (show P ⟶ simplex z.m from z.factor)) := by
  let v := (show Q.points →o P.points from k)
  let u (i) := z.factor (v (y.surj i).choose)
  have hu (i) : z.face (u i) = y.face i := by
    refine (z.eq _).trans ?_
    have e := y.eq (y.surj i).choose
    rw [(y.surj i).choose_spec] at e
    exact e.symm
  let t : ⦋y.m⦌ ⟶ ⦋z.m⦌ := SimplexCategory.mkHom ⟨u,fun i j h =>
    z.face.le_iff_le.mp (by rw [hu,hu]; exact y.face.monotone h)⟩
  refine ⟨t,SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext hu)),?_⟩
  apply OrderHom.ext
  funext x
  apply z.face.injective
  exact (hu (y.factor x)).trans ((y.eq x).trans (z.eq _).symm)

end Image
end Chain
end RSTT.Triangulated
