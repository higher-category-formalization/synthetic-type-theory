module
public import UniverseExtension.Theorem

/-! Equivalence extension by factorization and replacement over a mono. -/

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty HigherToposTheory

namespace RSTT.Simplicial.UniverseExtension
universe u v

variable {C : Type u} [Category.{v} C] [ModelCategory C] [Adhesive C]
  {P A B : C}

/-- Given a weak equivalence P → E over A, with E the restriction of
a fibration V → B, extend both the domain and the weak equivalence.
Only monicity of the base map is used, and no properness is needed. -/
theorem equivalence_extension (cof : cofibrations C = monomorphisms C)
    (adj : ∀ ⦃D R : C⦄ (m : D ⟶ R), Mono m → (Over.pullback m).IsLeftAdjoint)
    {E V : C} (i : A ⟶ B) [Mono i] (p : P ⟶ A) [Fibration p]
    (a : V ⟶ B) [Fibration a] (π : E ⟶ A) (m : E ⟶ V)
    (base : IsPullback π m i a) (g : P ⟶ E) [WeakEquivalence g] (gp : g ≫ π = p) :
    ∃ (Q : C) (k : P ⟶ Q) (f : Q ⟶ V), k ≫ f = g ≫ m ∧
      IsPullback p k i (f ≫ a) ∧ Fibration (f ≫ a) ∧ WeakEquivalence f := by
  let F := factorizationData (cofibrations C) (trivialFibrations C) (g ≫ m)
  let r := F.p
  obtain ⟨_, _⟩ := (mem_trivialFibrations_iff _).mp F.hp
  let u := pullback.fst m r
  let v := pullback.snd m r
  let j := pullback.lift g F.i (show g ≫ m = F.i ≫ r from F.fac.symm)
  have ju : j ≫ u = g := pullback.lift_fst ..
  have jv : j ≫ v = F.i := pullback.lift_snd ..
  let sq := IsPullback.of_hasPullback m r
  have : Mono F.i := by
    have h := F.hi
    rw (occs := .pos [1]) [cof] at h
    exact h
  have : Cofibration j := by
    rw [cofibration_iff]
    rw (occs := .pos [1]) [cof]
    exact mono_of_mono_fac jv
  have h := (trivialFibrations C).of_isPullback sq.flip F.hp
  have : WeakEquivalence u := ((mem_trivialFibrations_iff _).mp h).2
  have : WeakEquivalence j := weakEquivalence_of_postcomp_of_fac ju
  have jp : j ≫ u ≫ π = p := by rw [← Category.assoc,ju,gp]
  obtain ⟨Q,k,n,kn,hk,hq,hn⟩ :=
    replace_restriction cof adj i p (r ≫ a) (u ≫ π) v (sq.paste_horiz base) j jp
  refine ⟨Q,k,n ≫ r,?_,?_,?_,inferInstance⟩
  · rw [← Category.assoc,kn,jv]; exact F.fac
  · rw [Category.assoc]; exact hk
  · rw [Category.assoc]; exact hq

/-- Trivial fibrations extend across every mono. -/
theorem extend_trivial (cof : cofibrations C = monomorphisms C)
    (adj : ∀ ⦃D R : C⦄ (m : D ⟶ R), Mono m → (Over.pullback m).IsLeftAdjoint)
    (i : A ⟶ B) [Mono i] (p : P ⟶ A) [Fibration p] [WeakEquivalence p] :
    ∃ (Q : C) (q : Q ⟶ B) (k : P ⟶ Q), IsPullback p k i q ∧ Fibration q ∧ WeakEquivalence q := by
  obtain ⟨Q,k,q,_,sq,hq,wq⟩ := equivalence_extension cof adj i p (𝟙 B) (𝟙 A) i
    (IsPullback.of_horiz_isIso ⟨by simp⟩) p (by simp)
  rw [Category.comp_id] at sq hq
  exact ⟨Q,q,k,sq,hq,wq⟩

end RSTT.Simplicial.UniverseExtension
