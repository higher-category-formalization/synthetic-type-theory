import TriangulatedModel.PathFibration

/-!
# Testing a weak equivalence on a union

Given a pushout along two monos, mapping into a fibrant cubical
space yields a homotopy pullback of Kan complexes. A weak equivalence
on both pieces and on their intersection gives one on the union.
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

variable {A B C D X Y : Cubes.{u}}

abbrev along (f : A ⟶ B) (X : Cubes.{u}) :=
  point.map ((pre f).app X)

theorem square (i : A ⟶ B) (f : X ⟶ Y) :
    along i X ≫ (mapping A).map f = (mapping B).map f ≫ along i Y :=
  NatTrans.congr_app (pre_comm_ihom_map i f) (op star)

theorem pull {a : A ⟶ B} {b : A ⟶ C} {r : B ⟶ D} {s : C ⟶ D}
    (h : IsPushout a b r s) (X : Cubes.{u}) :
    IsPullback (along r X) (along s X) (along a X) (along b X) := by
  refine IsPullback.map point.{u} (f := (pre r).app X) (g := (pre s).app X)
    (h := (pre a).app X) (i := (pre b).app X) ?_
  refine IsPullback.mk' ?_ ?_ ?_
  · simp only [← NatTrans.comp_app, ← pre_map, h.w]
  · intro T l m e g
    apply uncurry_injective
    have w := (tensorRight T).map_isPushout h
    apply w.hom_ext
    · exact (uncurry_pre_app X l r).symm.trans
        ((congrArg uncurry e).trans (uncurry_pre_app X m r))
    · exact (uncurry_pre_app X l s).symm.trans
        ((congrArg uncurry g).trans (uncurry_pre_app X m s))
  · intro T l m e
    have w := (tensorRight T).map_isPushout h
    have q : a ▷ T ≫ uncurry l = b ▷ T ≫ uncurry m := by
      rw [← uncurry_pre_app, ← uncurry_pre_app, e]
    exact ⟨curry (w.desc _ _ q),
      (curry_pre_app _ _).trans ((congrArg curry (w.inl_desc _ _ q)).trans (curry_uncurry l)),
      (curry_pre_app _ _).trans ((congrArg curry (w.inr_desc _ _ q)).trans (curry_uncurry m))⟩

def terminalProblem (i : A ⟶ B) (X : Cubes.{u}) :
    internalHom.PullbackObjObj i (terminal.from X) :=
  let ht := terminalIsTerminal.isTerminalObj (ihom B) _
  let ht' := terminalIsTerminal.isTerminalObj (ihom A) _
  { pt := (ihom A).obj X
    fst := 𝟙 _
    snd := ht.from _
    isPullback := IsPullback.mk' (ht'.hom_ext _ _)
      (fun _ _ _ e _ => (cancel_mono (𝟙 _)).mp e)
      (fun _ f _ _ => ⟨f,Category.comp_id _,ht.hom_ext _ _⟩)
    π := (pre i).app X
    π_fst := Category.comp_id _
    π_snd := ht.hom_ext _ _ }

theorem along_fibration (i : A ⟶ B) [hi : Mono i] (X : Cubes.{u}) [IsFibrant X] :
    Fibration (along i X) := by
  refine Rows.component ((pre i).app X) ?_ (op star)
  rw [fibration_iff, ← trivialCofibrations_rlp]
  intro K L j hj
  obtain ⟨c,w⟩ := (mem_trivialCofibrations_iff _).mp hj
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor Cubes.{u}) i j
  exact (ParametrizedAdjunction.hasLiftingProperty_iff internalHomAdjunction₂ P
    (terminalProblem i X)).mp (MorphismProperty.hasLiftingProperty_of_wfs _ _
      (pushout_trivial hi ((cof_iff j).mp c) (.inr w) P)
      (mem_fibrations (terminal.from X)))

theorem glue {a : A ⟶ B} {b : A ⟶ C} {r : B ⟶ D} {s : C ⟶ D}
    (h : IsPushout a b r s) [Mono a] [Mono b] [IsFibrant X] [IsFibrant Y]
    (f : X ⟶ Y) (ha : WeakEquivalence ((mapping A).map f))
    (hb : WeakEquivalence ((mapping B).map f)) (hc : WeakEquivalence ((mapping C).map f)) :
    WeakEquivalence ((mapping D).map f) := by
  let R : FibrantCospanResolution (along a X) (along b X) :=
    { base := (mapping A).obj Y
      left := (mapping B).obj Y
      right := (mapping C).obj Y
      f := along a Y
      g := along b Y
      i := (mapping B).map f
      j := (mapping C).map f
      k := (mapping A).map f
      i_f := (square _ _).symm
      j_g := (square _ _).symm
      fibrant_base := mapping_kan _ _
      fibration_f := along_fibration _ _
      fibration_g := along_fibration _ _
      weakEquivalence_k := ha
      weakEquivalence_i := hb
      weakEquivalence_j := hc }
  have := along_fibration a X
  have e := (isHomotopyPullback_iff _ R).mp
    (isHomotopyPullback_of_isPullback (pull h X) (.inl ⟨mapping_kan A X,mapping_kan C X⟩))
  have t : (mapping D).map f ≫ (pull h Y).isoPullback.hom = R.comparison (pull h X).toCommSq := by
    apply pullback.hom_ext
    · rw [Category.assoc, IsPullback.isoPullback_hom_fst, ← square]
      exact (R.comparison_fst _).symm
    · rw [Category.assoc, IsPullback.isoPullback_hom_snd, ← square]
      exact (R.comparison_snd _).symm
  exact weakEquivalence_of_postcomp_of_fac t

end Simplicial
end RSTT.Triangulated
