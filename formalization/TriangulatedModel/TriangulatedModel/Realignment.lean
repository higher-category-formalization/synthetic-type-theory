import TriangulatedModel.Align
/-!
# Relative classification of injective fibrations

The small diagram of slots, its eligibility and the splitting of the
injective replacement all extend. Both horizontal arrows of a
prescribed pullback square are kept on the specified subobject.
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

namespace Universe

variable {E B D A : Cubes.{u+1}} {p : E ⟶ B} {d : D ⟶ A}
  {i : D ⟶ E} {j : A ⟶ B} {c : A ⟶ U.{u}} {g : D ⟶ Total.{u}}

abbrev Family := pullback all.{u} (inclusion all)

abbrev proj : U.{u} ⟶ locus all := Split.proj replaced
abbrev val : Total.{u} ⟶ Family := Split.val replaced

abbrev project : U.{u} ⟶ diagram.obj codes := proj ≫ inclusion all
abbrev value : Total.{u} ⟶ diagram.obj terms := val ≫ pullback.fst _ _

theorem generic_square : IsPullback value.{u} generic all project :=
  (Split.square replaced).paste_horiz (IsPullback.of_hasPullback _ _)

variable (s : IsPullback i d p j) (t : IsPullback g d generic c)

theorem relative_all [Mono j] (s : IsPullback i d p j) (t : IsPullback g d generic c)
    (h : IsSmall p) :
    ∃ (f : B ⟶ diagram.obj codes.{u}) (k : E ⟶ diagram.obj terms.{u}),
      IsPullback k p all f ∧ j ≫ f = c ≫ project ∧ i ≫ k = g ≫ value := by
  let s' := s.map raw
  let g' := raw.map (g ≫ value) ≫ uncurryEquiv.counitIso.hom.app terms
  let c' := raw.map (c ≫ project) ≫ uncurryEquiv.counitIso.hom.app codes
  have t' : IsPullback g' (raw.map d) forget c' :=
    IsPullback.of_forall_isPullback_app fun I =>
      ((t.paste_horiz generic_square).app I.1).app I.2
  let S : Chart (raw.map p) := Align.align s' t' (shrink h)
  let f := uncurryEquiv.unitIso.hom.app B ≫ diagram.map (Chart.classify S)
  let k := uncurryEquiv.unitIso.hom.app E ≫ diagram.map (Chart.tag S)
  refine ⟨f,k,?_,?_,?_⟩
  · exact IsPullback.of_forall_isPullback_app fun a =>
      IsPullback.of_forall_isPullback_app fun b => (Chart.cartesian S).app (a,b)
  · apply NatTrans.ext
    funext a
    apply NatTrans.ext
    funext b
    exact NatTrans.congr_app (Align.names s' t' (shrink h)) (a,b)
  · apply NatTrans.ext
    funext a
    apply NatTrans.ext
    funext b
    exact NatTrans.congr_app (Align.tags s' t' (shrink h)) (a,b)

theorem relative_rows [Mono j] (s : IsPullback i d p j) (t : IsPullback g d generic c)
    (h : IsSmall p) (hp : RowFib p) :
    ∃ (f : B ⟶ locus all.{u}) (k : E ⟶ Family.{u}),
      IsPullback k p P f ∧ j ≫ f = c ≫ proj ∧ i ≫ k = g ≫ val := by
  obtain ⟨f,k,sq,hw,hk⟩ := relative_all s t h
  have e : j ≫ code sq hp = c ≫ proj := by
    rw [← cancel_mono (inclusion all), Category.assoc, code_comp, hw]
    exact (Category.assoc _ _ _).symm
  refine ⟨code sq hp,mark sq hp,code_square sq hp,e,?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc, mark, pullback.lift_fst, hk, Category.assoc]
  · rw [Category.assoc, mark, pullback.lift_snd, ← Category.assoc, s.w, Category.assoc, e,
      ← Category.assoc, ← t.w, Category.assoc, Category.assoc]
    exact congrArg (g ≫ ·) (Split.square replaced).w.symm

theorem relative [Mono j] (s : IsPullback i d p j) (t : IsPullback g d generic c)
    (h : IsSmall p) [hp : Fibration p] :
    ∃ (f : B ⟶ U.{u}) (k : E ⟶ Total.{u}),
      IsPullback k p generic f ∧ j ≫ f = c ∧ i ≫ k = g := by
  obtain ⟨b,l,u,hb,hl⟩ := relative_rows s t h (fun a => Rows.component _ hp a)
  obtain ⟨f,k,v,_,hv,e⟩ := Split.relative replaced u row_P j c hb.symm
  refine ⟨f,k,v,e,(Split.square replaced).hom_ext ?_ ?_⟩
  · rw [Category.assoc, hv]
    exact hl
  · rw [Category.assoc, v.w, ← Category.assoc, s.w, Category.assoc, e]
    exact t.w.symm

end Universe
end RSTT.Triangulated
