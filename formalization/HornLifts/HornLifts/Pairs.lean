import HornLifts.Reflexive

/-! # Reading a pair of triangles from a vertex

The two triangles have the same long edge. The first is over the
degeneracy repeating 1 and the second over the degeneracy repeating 0.
-/

open CategoryTheory Limits SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.CartesianTriangle (read read_pack read_injective read_last pack)
open scoped Simplicial

universe u
noncomputable section
namespace RSTT.Grothendieck.HornLifts.Input
set_option backward.isDefEq.respectTransparency false

variable {Y : SSet.{u}} {q : Y ⟶ Δ[1]} {a : Δ[1] ⟶ Y} (d : Input q a)

abbrev Transport :=
  {t : Δ[2] ⟶ Y // stdSimplex.δ 0 ≫ t = d.seam ∧
    stdSimplex.δ 2 ≫ t = d.other ∧ t ≫ q = stdSimplex.σ 1}

@[ext] structure Pair where
  first : d.Transport
  second : Δ[2] ⟶ Y
  final : stdSimplex.δ 0 ≫ second = a
  shared : stdSimplex.δ 1 ≫ second = stdSimplex.δ 1 ≫ first.val
  over : second ≫ q = stdSimplex.σ 0

theorem pair_iff (k : Δ[0] ⟶ d.transports) (v : Δ[0] ⟶ leftJoinExtensions a) :
    v ≫ restrict q a 0 = k ≫ d.normalize ↔
      stdSimplex.δ 1 ≫ read v = stdSimplex.δ 1 ≫ (d.inner.triangles k).val ∧
      read v ≫ q = stdSimplex.σ 0 := by
  let b := dataEquiv (k ≫ d.normalize)
  have h : b.point = k ≫ d.normalize := dataEquiv.symm_apply_apply _
  have hs : b.side = stdSimplex.δ 1 ≫ (d.inner.triangles k).val := by
    rw [← b.point_fst, h, Category.assoc, normalize, pullback.lift_fst, ← Category.assoc,
      readRestrictTo]
    rfl
  rw [← h, b.over_iff, hs, b.base_unique d.over]
  rfl

def pairs : (Δ[0] ⟶ d.fillers) ≃ d.Pair where
  toFun w := by
    let v := w ≫ pullback.fst (restrict q a 0) d.normalize
    let k := w ≫ pullback.snd (restrict q a 0) d.normalize
    have h : v ≫ restrict q a 0 = k ≫ d.normalize := by
      unfold k v
      rw [Category.assoc, Category.assoc, pullback.condition]
    exact ⟨d.inner.triangles k, read v, read_last _, ((d.pair_iff k v).mp h).1,
      ((d.pair_iff k v).mp h).2⟩
  invFun z :=
    let k := d.inner.triangles.symm z.first
    let v : Δ[0] ⟶ leftJoinExtensions a := pack z.second (by
      rw [← Category.assoc,lastFace,z.final])
    pullback.lift v k ((d.pair_iff k v).mpr (by
      rw [show read v = z.second from read_pack ..,
        show d.inner.triangles k = z.first from Equiv.apply_symm_apply ..]
      exact ⟨z.shared,z.over⟩))
  left_inv w := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      exact read_injective _ (read_pack ..)
    · rw [pullback.lift_snd]
      exact Equiv.symm_apply_apply ..
  right_inv z := by
    apply Pair.ext
    · simp only [pullback.lift_snd, Equiv.apply_symm_apply]
    · simp only [pullback.lift_fst, read_pack]

end RSTT.Grothendieck.HornLifts.Input
