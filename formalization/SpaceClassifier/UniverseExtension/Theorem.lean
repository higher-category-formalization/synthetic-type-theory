module
public import UniverseExtension.Largest

/-! A small model category argument for the fibration extension property. -/

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty HigherToposTheory

namespace RSTT.Simplicial.UniverseExtension
universe u v

variable {C : Type u} [Category.{v} C] [ModelCategory C] [Adhesive C]
  {P A B : C}

/-- Replace the restriction of a fibration to A by an acyclic subobject
over A. The resulting comparison over B is itself a weak equivalence. -/
theorem replace_restriction (cof : cofibrations C = monomorphisms C)
    (adj : ∀ ⦃D R : C⦄ (m : D ⟶ R), Mono m → (Over.pullback m).IsLeftAdjoint)
    {R E : C} (i : A ⟶ B) [Mono i] (p : P ⟶ A) [Fibration p]
    (a : R ⟶ B) [Fibration a] (π : E ⟶ A) (m : E ⟶ R)
    (base : IsPullback π m i a) (j : P ⟶ E) [Cofibration j] [WeakEquivalence j]
    (jp : j ≫ π = p) :
    ∃ (Q : C) (k : P ⟶ Q) (n : Q ⟶ R), k ≫ n = j ≫ m ∧
      IsPullback p k i (n ≫ a) ∧ Fibration (n ≫ a) ∧ WeakEquivalence n := by
  have hm : Mono m := base.mono_snd_of_mono
  have : Mono j := by
    have e := mem_cofibrations j
    rw [cof] at e
    exact e
  have := adj m hm
  obtain ⟨Q,k,n,hn,cut,largestQ⟩ := largest j m
  refine ⟨Q,k,n,cut.w.symm,?_,retract_display cof i p a π m base.w.symm j jp k n cut ?_⟩
  · exact (congrArg (fun h => IsPullback h k i (n ≫ a)) jp).mp (cut.paste_horiz base)
  · intro f s hf h
    apply largestQ
    let x := pullback.fst f m
    let y := pullback.snd f m
    have point : x ≫ f = y ≫ m := pullback.condition
    have z : (y ≫ π) ≫ i = x ≫ a := by
      rw [Category.assoc,base.w,← Category.assoc,← point,Category.assoc,hf]
    let d := base.lift (y ≫ π) x z
    have dm : d ≫ m = x := base.lift_snd ..
    refine ⟨d ≫ s,(cancel_mono m).mp ?_⟩
    change ((d ≫ s) ≫ j) ≫ m = y ≫ m
    rw [Category.assoc,Category.assoc,← h,← Category.assoc,dm,point]

/-- In an adhesive right proper model category with cofibrations the monos,
a fibration extends across any acyclic cofibration if base change along
monos has a right adjoint. No classifier is required. -/
theorem extend (cof : cofibrations C = monomorphisms C) (proper : IsRightProper C)
    (adj : ∀ ⦃D R : C⦄ (m : D ⟶ R), Mono m → (Over.pullback m).IsLeftAdjoint)
    (i : A ⟶ B) [Cofibration i] [WeakEquivalence i] (p : P ⟶ A) [Fibration p] :
    ∃ (Q : C) (q : Q ⟶ B) (k : P ⟶ Q), IsPullback p k i q ∧ Fibration q := by
  let F := factorizationData (trivialCofibrations C) (fibrations C) (p ≫ i)
  let a := F.p
  have : Fibration a := (fibration_iff _).mpr F.hp
  have mono_of_cof {X Y : C} (x : X ⟶ Y) [Cofibration x] : Mono x := by
    have e := mem_cofibrations x
    rw [cof] at e
    exact e
  obtain ⟨_, _⟩ := (mem_trivialCofibrations_iff _).mp F.hi
  have : Mono F.i := mono_of_cof _
  have : Mono i := mono_of_cof _
  let π := pullback.fst i a
  let m := pullback.snd i a
  let j := pullback.lift p F.i (show p ≫ i = F.i ≫ a from F.fac.symm)
  have jm : j ≫ m = F.i := pullback.lift_snd ..
  have jp : j ≫ π = p := pullback.lift_fst ..
  have base : IsPullback π m i a := IsPullback.of_hasPullback i a
  have : Mono m := base.mono_snd_of_mono
  have hj := mono_of_mono_fac jm
  have : Cofibration j := by rw [cofibration_iff,cof]; exact hj
  have : WeakEquivalence m :=
    (isRightProper_iff _).mp proper base inferInstance inferInstance
  have : WeakEquivalence j := weakEquivalence_of_postcomp_of_fac jm
  obtain ⟨Q,k,n,_,sq,hq,_⟩ := replace_restriction cof adj i p a π m base j jp
  exact ⟨Q,n ≫ a,k,sq,hq⟩

end RSTT.Simplicial.UniverseExtension
