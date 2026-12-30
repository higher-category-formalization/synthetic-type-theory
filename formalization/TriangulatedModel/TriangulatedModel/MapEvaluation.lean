import TriangulatedModel.MapCode

/-!
# Weak equivalences represented by function codes

Computing the action on an arbitrary presentation of the input and
output families exhibits the coded map as isomorphic to the given map.
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Universe.Maps
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
attribute [local instance] kanQuillenModelCategory

variable {A E T : Cubes.{u+1}} (a : A ⟶ base.{u})

abbrev source := pullback a srcDisplay
abbrev target := pullback a tgtDisplay
abbrev dom : source a ⟶ A := pullback.fst a srcDisplay
abbrev cod : target a ⟶ A := pullback.fst a tgtDisplay
abbrev arg : source a ⟶ Total.{u} := pullback.snd a srcDisplay ≫ pullback.snd src.{u} generic
abbrev img : target a ⟶ Total.{u} := pullback.snd a tgtDisplay ≫ pullback.snd tgt.{u} generic

theorem source_sq : IsPullback (arg a) (dom a) generic (a ≫ src) :=
  (IsPullback.of_hasPullback a srcDisplay).flip.paste_horiz
    (IsPullback.of_hasPullback src.{u} generic).flip

theorem target_sq : IsPullback (img a) (cod a) generic (a ≫ tgt) :=
  (IsPullback.of_hasPullback a tgtDisplay).flip.paste_horiz
    (IsPullback.of_hasPullback tgt.{u} generic).flip

@[reassoc] theorem atCode_over : atCode a ≫ cod a = dom a :=
  Split.act_first opMap (Over.mk a)

theorem atCode_result {k : E ⟶ source a} {p : E ⟶ A} {x : E ⟶ Total.{u}}
    (kp : k ≫ dom a = p) (kx : k ≫ arg a = x)
    (h : x ≫ generic = (p ≫ a) ≫ src) :
    k ≫ atCode a ≫ img a = result h := by
  have e : k ≫ pullback.snd a srcDisplay = pullback.lift (p ≫ a) x h.symm := by
    apply pullback.hom_ext
    · rw [Category.assoc,← pullback.condition,pullback.lift_fst,← Category.assoc]
      exact congrArg (· ≫ a) kp
    · rw [Category.assoc,pullback.lift_snd]; exact kx
  have u : atCode a ≫ pullback.snd a tgtDisplay = pullback.snd a srcDisplay ≫ action :=
    Split.act_second opMap (Over.mk a)
  rw [img,← Category.assoc (atCode a),u,Category.assoc,← Category.assoc,e,action_result]

def same {x : A ⟶ U.{u}} {k : E ⟶ Total} {p : E ⟶ A} {l : T ⟶ Total} {q : T ⟶ A}
    (s : IsPullback k p generic x) (t : IsPullback l q generic x) : E ≅ T :=
  s.isoPullback ≪≫ t.isoPullback.symm

@[reassoc] theorem same_tag {x : A ⟶ U.{u}} {k : E ⟶ Total} {p : E ⟶ A}
    {l : T ⟶ Total} {q : T ⟶ A}
    (s : IsPullback k p generic x) (t : IsPullback l q generic x) :
    (same s t).hom ≫ l = k := by
  rw [same,Iso.trans_hom,Iso.symm_hom,Category.assoc,t.isoPullback_inv_fst,s.isoPullback_hom_fst]

@[reassoc] theorem same_base {x : A ⟶ U.{u}} {k : E ⟶ Total} {p : E ⟶ A}
    {l : T ⟶ Total} {q : T ⟶ A}
    (s : IsPullback k p generic x) (t : IsPullback l q generic x) :
    (same s t).hom ≫ q = p := by
  rw [same,Iso.trans_hom,Iso.symm_hom,Category.assoc,t.isoPullback_inv_snd,s.isoPullback_hom_snd]

theorem Data.weak (D : Data A E) (g : E ⟶ T) [WeakEquivalence g]
    {v : T ⟶ Total.{u}} {q : T ⟶ A} (t : IsPullback v q generic D.y)
    (gv : g ≫ v = D.val) (gq : g ≫ q = D.p) :
    WeakEquivalence (atCode D.code) := by
  have s₁ : IsPullback (Maps.arg D.code) (dom D.code) generic D.x := by
    rw [← D.code_src]; exact source_sq D.code
  have t₁ : IsPullback (img D.code) (cod D.code) generic D.y := by
    rw [← D.code_tgt]; exact target_sq D.code
  let e := same D.square s₁
  let f := same t t₁
  have w : e.hom ≫ atCode D.code = g ≫ f.hom := by
    apply t₁.hom_ext
    · rw [Category.assoc,Category.assoc,same_tag,gv]
      exact (atCode_result D.code (same_base D.square s₁) (same_tag D.square s₁)
        (D.valid D.code D.code_ends)).trans D.beta
    · rw [Category.assoc,Category.assoc,atCode_over,same_base,same_base,gq]
  rw [← weakEquivalence_precomp_iff e.hom,w]
  infer_instance

def idData : Data U.{u} Total where
  x := 𝟙 _
  y := 𝟙 _
  p := generic
  arg := 𝟙 _
  val := 𝟙 _
  square := IsPullback.of_horiz_isIso ⟨by simp⟩
  out := by simp

def name : U.{u} ⟶ base.{u} := idData.code

theorem name_ends : name.{u} ≫ ends = prod.lift (𝟙 _) (𝟙 _) := idData.code_ends

theorem name_weak : WeakEquivalence (atCode name.{u}) :=
  idData.weak (𝟙 _) idData.square (by simp [idData]) (by simp [idData])

end RSTT.Triangulated.Universe.Maps
