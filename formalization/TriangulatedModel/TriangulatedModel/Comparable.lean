import TriangulatedModel.MappingGlue

/-!
# Comparability as a test for simplicial types

A presentation of the proposition i ≤ j ∨ j ≤ i is a subobject with
the indicated image at every cell. We test all contexts and use full
vertical mapping spaces. In a right Kan extension the restriction
maps for such subobjects are even isomorphisms of internal homs.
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


open MonoidalCategory MonoidalClosed

namespace Simplicial
variable {A B X Y : Cubes.{u}}

def Comparable {P : Shape} (i j : Interval.Value.{u} P) : Prop := i ≤ j ∨ j ≤ i

def Covers (k : A ⟶ B) (i j : B ⟶ interval) : Prop :=
  ∀ P d (x : (B.obj P).obj d),
    (∃ y, (k.app P).app d y = x) ↔
    Comparable (P := P.unop) ((i.app P).app d x) ((j.app P).app d x)

def IsSimp (X : Cubes.{u}) :=
  ∀ ⦃A B : Cubes.{u}⦄ (k : A ⟶ B) [Mono k] (i j : B ⟶ interval), Covers k i j →
    WeakEquivalence (along k X)

theorem comparable_chain (n : ℕ)
    (i j : Interval.Value.{u} (Shape.chain ⦋n⦌)) : Comparable i j := by
  by_cases h : ∀ x, i.down x ≤ j.down x
  · exact .inl h
  push Not at h
  obtain ⟨x,hx⟩ := h
  right
  intro y
  rcases le_total (show Fin (n+1) from y) (show Fin (n+1) from x) with h|h
  · have e : j.down y ≤ j.down x := j.down.monotone h
    change j.down y ≤ i.down y
    omega
  · have e : i.down x ≤ i.down y := i.down.monotone h
    change j.down y ≤ i.down y
    omega

theorem covers_iso {k : A ⟶ B} [hk : Mono k] {i j : B ⟶ interval} (h : Covers k i j) :
    IsIso (restrict.map k) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro P
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro d
  rw [isIso_iff_bijective]
  have ht := (NatTrans.mono_iff_mono_app _).mp hk (Shape.incl.op.obj P)
  refine ⟨(mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app _).mp ht d), ?_⟩
  intro x
  exact (h _ d x).mpr (comparable_chain P.unop.len _ _)

theorem pre_iso (k : A ⟶ B) [IsIso (restrict.map k)] (T : Simplices.{u}) :
    IsIso ((pre k).app (embed.obj T)) := by
  apply isIso_of_yoneda_map_bijective
  intro D
  let e := inclusion.homEquiv (A ⊗ D) T
  let d := inclusion.homEquiv (B ⊗ D) T
  let v := restrict.map (k ▷ D)
  have : IsIso v := inferInstanceAs (IsIso ((restrict.map k) ▷ restrict.obj D))
  let a := ihom.adjunction A
  let b := ihom.adjunction B
  let r := (((b.homEquiv D (embed.obj T)).symm.trans d.symm).trans
    (Iso.homCongr (asIso v).symm (Iso.refl T))).trans (e.trans (a.homEquiv D (embed.obj T)))
  suffices t : (fun l => l ≫ (pre k).app (embed.obj T)) = r from t ▸ r.bijective
  funext l
  change l ≫ _ = curry (e (v ≫ d.symm (uncurry l) ≫ 𝟙 T))
  rw [Category.comp_id]
  unfold v d e
  rw [inclusion.homEquiv_naturality_left, Equiv.apply_symm_apply, ← curry_pre_app, curry_uncurry]

theorem embedded (T : Simplices.{u}) : IsSimp (embed.obj T) := by
  intro A B k hk i j h
  have := covers_iso h
  have := pre_iso k T
  unfold along
  infer_instance

theorem transfer [IsFibrant X] [IsFibrant Y] (f : X ⟶ Y) [WeakEquivalence f]
    (hy : IsSimp Y) : IsSimp X := by
  intro A B k hk i j c
  have := hy k i j c
  have := (parameters_quillen A).map_fibrant_weakEquivalence f
  have := (parameters_quillen B).map_fibrant_weakEquivalence f
  exact weakEquivalence_of_postcomp_of_fac (square k f)

theorem from_cover {k : A ⟶ B} [Mono k] {i j : B ⟶ interval} (c : Covers k i j)
    (hx : IsSimp X) (hy : IsSimp Y) (f : X ⟶ Y)
    (h : WeakEquivalence ((mapping A).map f)) :
    WeakEquivalence ((mapping B).map f) := by
  have := hx k i j c
  have := hy k i j c
  exact weakEquivalence_of_postcomp_of_fac (square k f).symm

end Simplicial
end RSTT.Triangulated
