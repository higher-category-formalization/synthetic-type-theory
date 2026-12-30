import TriangulatedModel.UniversalProduct
import TriangulatedModel.LocalEquivalence

/-!
# Codes for candidates for a small model

A candidate over x : X → B consists of a small fibrant family over X
and a map of that family to the possibly large target r over x.
The universal property is stated with respect to an arbitrary given
pullback presentation and gives uniqueness of the classifying map.
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Universe.Local
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
attribute [local instance] kanQuillenModelCategory

variable {B T X E : Cubes.{u+1}} (r : T ⟶ B)

abbrev left (B : Cubes.{u+1}) : U.{u} ⨯ B ⟶ U.{u} := prod.fst
abbrev right (B : Cubes.{u+1}) : U.{u} ⨯ B ⟶ B := prod.snd
abbrev arg (B : Cubes.{u+1}) := pullback.fst (left B) generic
abbrev tag (B : Cubes.{u+1}) := pullback.snd (left B) generic
abbrev family := pullback.fst (arg B ≫ right B) r
abbrev read := pullback.snd (arg B ≫ right B) r
abbrev base := Products.object (arg B) (family r)
abbrev π := Products.display (arg B) (family r)
abbrev src := π r ≫ left B
abbrev tgt := π r ≫ right B
abbrev display := pullback.fst (π r) (arg B)
abbrev input := pullback.snd (π r) (arg B) ≫ tag B
abbrev value := Products.ev (arg B) (family r) ≫ read r

theorem square : IsPullback (input r) (display r) generic (src r) :=
  (IsPullback.of_hasPullback _ _).flip.paste_horiz (IsPullback.of_hasPullback _ _).flip

@[reassoc] theorem over : value r ≫ r = display r ≫ tgt r := by
  have w : read r ≫ r = family r ≫ arg B ≫ right B := pullback.condition.symm
  rw [value,Category.assoc,w,← Category.assoc,Products.ev_over,← Category.assoc,
    ← pullback.condition,Category.assoc]

def action : Over.mk (display r) ⟶ Over.mk (pullback.fst (tgt r) r) :=
  Over.homMk (pullback.lift (display r) (value r) (over r).symm) (pullback.lift_fst _ _ _)

@[reassoc] theorem action_read :
    (action r).left ≫ pullback.snd (tgt r) r = value r := pullback.lift_snd _ _ _

theorem universal (p : E ⟶ X) (u : E ⟶ Total.{u}) (a : X ⟶ U.{u}) (s : IsPullback u p generic a)
    (x : X ⟶ B) (v : E ⟶ T) (w : v ≫ r = p ≫ x) :
    ∃! z : X ⟶ base r, z ≫ src r = a ∧ z ≫ tgt r = x ∧
      ∃ k, k ≫ display r = p ≫ z ∧ k ≫ input r = u ∧ k ≫ value r = v := by
  let l := prod.lift a x
  have ll : l ≫ left B = a := prod.lift_fst _ _
  have lr : l ≫ right B = x := prod.lift_snd _ _
  let m := pullback.lift (p ≫ l) u (show (p ≫ l) ≫ left B = u ≫ generic by
    rw [Category.assoc,ll,s.w])
  have mf : m ≫ arg B = p ≫ l := pullback.lift_fst _ _ _
  have ms : m ≫ tag B = u := pullback.lift_snd _ _ _
  have t : IsPullback m p (arg B) l := by
    refine IsPullback.of_right ?_ mf (IsPullback.of_hasPullback _ _).flip
    change IsPullback (m ≫ tag B) p generic (l ≫ left B)
    rw [ms,ll]; exact s
  let g := pullback.lift m v (show m ≫ arg B ≫ right B = v ≫ r by
    rw [← Category.assoc,mf,Category.assoc,lr,w])
  have gf : g ≫ family r = m := pullback.lift_fst _ _ _
  have gs : g ≫ read r = v := pullback.lift_snd _ _ _
  obtain ⟨z,⟨zl,k,kf,ks,ke⟩,uniq⟩ := Products.universal _ _ t g gf
  refine ⟨z,⟨?_,?_,k,kf,?_,?_⟩,?_⟩
  · rw [src,← Category.assoc,zl]; exact ll
  · rw [tgt,← Category.assoc,zl]; exact lr
  · rw [input,← Category.assoc,ks,ms]
  · rw [value,← Category.assoc,ke,gs]
  · rintro b ⟨ba,bx,y,yf,ys,ye⟩
    have bl : b ≫ π r = l := by
      apply prod.hom_ext
      · rw [Category.assoc]; exact ba.trans ll.symm
      · rw [Category.assoc]; exact bx.trans lr.symm
    have ym : y ≫ pullback.snd (π r) (arg B) = m := by
      apply pullback.hom_ext
      · change (_ ≫ _) ≫ arg B = _
        rw [Category.assoc,← pullback.condition,← Category.assoc]
        change (y ≫ display r) ≫ π r = m ≫ arg B
        rw [yf,Category.assoc,bl,mf]
      · rw [Category.assoc]; exact ys.trans ms.symm
    refine uniq b ⟨bl,y,yf,ym,?_⟩
    apply pullback.hom_ext
    · rw [Category.assoc,Products.ev_over,ym]; exact gf.symm
    · rw [Category.assoc]; exact ye.trans gs.symm

end RSTT.Triangulated.Universe.Local
