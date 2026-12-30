import TriangulatedModel.ModelCodes

/-!
# Extending model codes over small pairs

Weak equivalences represented by codes are compared on the given
presentations. Realignment and the uniqueness of transposes recover
the original map of codes on the subobject.
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Universe.Local
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
attribute [local instance] kanQuillenModelCategory

variable {B T X E A : Cubes.{u+1}} (r : T ⟶ B) (a : A ⟶ base r)

abbrev atCode := ((Split.act (action r)).app (Over.mk a)).left
abbrev dom := pullback.fst a (display r)
abbrev cod := pullback.fst a (pullback.fst (tgt r) r)
abbrev fromDom := pullback.snd a (display r)
abbrev fromCod := pullback.snd a (pullback.fst (tgt r) r) ≫ pullback.snd (tgt r) r
abbrev label := fromDom r a ≫ input r

theorem source_sq : IsPullback (label r a) (dom r a) generic (a ≫ src r) :=
  (IsPullback.of_hasPullback _ _).flip.paste_horiz (square r)

theorem target_sq : IsPullback (fromCod r a) (cod r a) r (a ≫ tgt r) :=
  (IsPullback.of_hasPullback _ _).flip.paste_horiz (IsPullback.of_hasPullback _ _).flip

theorem from_over : fromDom r a ≫ display r = dom r a ≫ a := pullback.condition.symm

theorem atCode_over : atCode r a ≫ cod r a = dom r a := Split.act_first _ _

theorem atCode_value : atCode r a ≫ fromCod r a = fromDom r a ≫ value r := by
  have w : atCode r a ≫ pullback.snd a (pullback.fst (tgt r) r) =
      fromDom r a ≫ (action r).left := Split.act_second _ _
  rw [fromCod,← Category.assoc,w,Category.assoc,action_read]

theorem weak_presentation (z : X ⟶ base r) (x : X ⟶ B) (zx : z ≫ tgt r = x)
    {p : E ⟶ X} {k : E ⟶ pullback (π r) (arg B)}
    (kp : k ≫ display r = p ≫ z)
    (s : IsPullback (k ≫ input r) p generic (z ≫ src r))
    (f : E ⟶ pullback x r) [WeakEquivalence f]
    (fv : k ≫ value r = f ≫ pullback.snd x r) (fp : f ≫ pullback.fst x r = p) :
    WeakEquivalence (atCode r z) := by
  subst x
  let d := Maps.same s (source_sq r z)
  let t := (target_sq r z).flip.isoPullback
  have dk : d.hom ≫ fromDom r z = k := by
    apply (square r).hom_ext
    · rw [Category.assoc]; exact Maps.same_tag s (source_sq r z)
    · rw [Category.assoc,from_over,← Category.assoc,Maps.same_base,kp]
  have w : d.hom ≫ atCode r z ≫ t.hom = f := by
    apply pullback.hom_ext
    · rw [Category.assoc,Category.assoc,show t.hom ≫ pullback.fst _ _ = cod r z from
        (target_sq r z).flip.isoPullback_hom_fst,atCode_over,Maps.same_base,fp]
    · rw [Category.assoc,Category.assoc,show t.hom ≫ pullback.snd _ _ = fromCod r z from
        (target_sq r z).flip.isoPullback_hom_snd,atCode_value,← Category.assoc,dk,fv]
  have := weakEquivalence_of_precomp_of_fac w
  exact weakEquivalence_of_postcomp_of_fac (show atCode r z ≫ t.hom = _ from rfl)

variable [Fibration r]

theorem extend_code (i : A ⟶ X) [Mono i] (hA : CellSmall A) (hX : CellSmall X)
    (x : X ⟶ B) (w : a ≫ tgt r = i ≫ x) (h : WeakEquivalence (atCode r a))
    (model : Model (pullback.fst x r)) :
    ∃ z : X ⟶ base r, i ≫ z = a ∧ z ≫ tgt r = x ∧ WeakEquivalence (atCode r z) := by
  let b := pullback.fst x r
  let v := pullback.snd x r
  have t : IsPullback v b r x := (IsPullback.of_hasPullback x r).flip
  have : Fibration b := (fibration_iff _).mpr ((fibrations _).of_isPullback t (mem_fibrations _))
  obtain ⟨ss,fs⟩ := (recognized (dom r a)).mp ⟨_,_,source_sq r a⟩
  let m := pullback.lift (cod r a ≫ i) (fromCod r a)
    (show (cod r a ≫ i) ≫ x = fromCod r a ≫ r by rw [Category.assoc,← w,(target_sq r a).w])
  have mb : m ≫ b = cod r a ≫ i := pullback.lift_fst _ _ _
  have mv : m ≫ v = fromCod r a := pullback.lift_snd _ _ _
  have cut : IsPullback (cod r a) m i b := by
    apply IsPullback.of_bot _ mb.symm t.flip
    rw [mv,← w]; exact (target_sq r a).flip
  obtain ⟨Q,k,f,e,s,hq,hf,hQ⟩ := extend i (dom r a) b (cod r a) m cut
    (atCode r a) (atCode_over r a) (cells_of_small _ ss hA) hA hX model
  obtain ⟨c,u,t',ic,ku⟩ := relative s.flip (source_sq r a) (small_of_cells (f ≫ b) hQ)
  obtain ⟨z,⟨zs,zt,l,ld,lu,lv⟩,_⟩ := universal r _ _ _ t' x (f ≫ v)
    (by rw [Category.assoc,t.w,Category.assoc])
  refine ⟨z,?_,zt,weak_presentation r z x zt ld (by rw [lu,zs]; exact t') f lv rfl⟩
  have eq := universal r _ _ _ (source_sq r a) (a ≫ tgt r) (fromDom r a ≫ value r)
    (by rw [Category.assoc,over,← Category.assoc,from_over,Category.assoc])
  refine eq.unique ⟨?_,?_,k ≫ l,?_,?_,?_⟩ ⟨rfl,rfl,fromDom r a,from_over r a,rfl,rfl⟩
  · rw [Category.assoc,zs,ic]
  · rw [Category.assoc,zt,w]
  · rw [Category.assoc,ld,← Category.assoc k,← s.w,Category.assoc]
  · rw [Category.assoc,lu,ku]
  · rw [Category.assoc,lv,← Category.assoc,e,Category.assoc,mv,atCode_value]

end RSTT.Triangulated.Universe.Local
