module

public import HigherToposTheory.Chapter1.ProperModelCategories
public import Mathlib.CategoryTheory.Adhesive.Basic

@[expose] public section

/-!
# A retract argument for extension of fibrations

Given a small factorization P ↪ R → B, write E = R ×_B A. If P ↪ E
is acyclic, fix a retraction E → P over A. The largest part Q of R
intersecting E in P admits a retraction over B. We deform the identity
of R on the union of E and Q, keeping Q fixed.
-/
open CategoryTheory Limits HomotopicalAlgebra MorphismProperty HigherToposTheory

namespace RSTT.Simplicial.UniverseExtension
universe u v

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {A B P E R D Q : C}

/-- Extend the second endpoint of a homotopy fixed on Q. The
homotopy exists on D by lifting against the endpoint fibration.
Its extension to R uses the trivial first endpoint map. -/
theorem deform (a : R ⟶ B) [Fibration a]
    (u : D ⟶ R) [Cofibration u] (t : Q ⟶ D) [Cofibration t] [WeakEquivalence t]
    (g : D ⟶ R) (over : g ≫ a = u ≫ a) (fixed : t ≫ g = t ≫ u) :
    ∃ f : R ⟶ R, u ≫ f = g ∧ f ≫ a = a ∧ WeakEquivalence f := by
  let diag := pullback.lift (𝟙 R) (𝟙 R) (show 𝟙 R ≫ a = 𝟙 R ≫ a from rfl)
  let p := factorizationData (trivialCofibrations C) (fibrations C) diag
  have : WeakEquivalence p.i := ((mem_trivialCofibrations_iff _).mp p.hi).2
  have : Fibration p.p := (fibration_iff _).mpr p.hp
  let x := pullback.fst a a
  let y := pullback.snd a a
  have e : p.i ≫ p.p ≫ x = 𝟙 R := by rw [← Category.assoc,p.fac]; exact pullback.lift_fst ..
  have : WeakEquivalence (p.p ≫ x) := weakEquivalence_of_precomp_of_fac e
  have : Fibration x := by
    apply (fibration_iff _).mpr
    exact (fibrations C).of_isPullback (IsPullback.of_hasPullback a a).flip (mem_fibrations a)
  let pair := pullback.lift u g over.symm
  have h : CommSq (t ≫ u ≫ p.i) t p.p pair := by
    constructor
    rw [Category.assoc, Category.assoc, p.fac]
    apply pullback.hom_ext <;> simp [diag,pair,fixed]
  have k : CommSq h.lift u (p.p ≫ x) (𝟙 R) := by
    constructor
    rw [← Category.assoc, h.fac_right, Category.comp_id]
    exact pullback.lift_fst ..
  refine ⟨k.lift ≫ p.p ≫ y, ?_, ?_, ?_⟩
  · rw [← Category.assoc, k.fac_left, ← Category.assoc, h.fac_right]
    exact pullback.lift_snd ..
  · have w : y ≫ a = x ≫ a := pullback.condition.symm
    rw [Category.assoc, Category.assoc, w, ← Category.assoc p.p, ← Category.assoc, k.fac_right,
      Category.id_comp]
  · have : WeakEquivalence k.lift := weakEquivalence_of_postcomp_of_fac k.fac_right
    have e' : p.i ≫ p.p ≫ y = 𝟙 R := by rw [← Category.assoc,p.fac]; exact pullback.lift_snd ..
    have : WeakEquivalence (p.p ≫ y) := weakEquivalence_of_precomp_of_fac e'
    infer_instance

/-- Let E be the part of R over A, and let Q meet E in precisely P.
Assume endomorphisms of R over B taking E into P land in Q. Then
Q → B is a retract of R → B and Q → R is a weak equivalence. -/
theorem retract_display [Adhesive C] (cof : cofibrations C = monomorphisms C)
    (i : A ⟶ B) (p : P ⟶ A) [Fibration p] (a : R ⟶ B) [Fibration a]
    (π : E ⟶ A) (m : E ⟶ R) [Mono m] (base : m ≫ a = π ≫ i)
    (j : P ⟶ E) [Cofibration j] [WeakEquivalence j] (jp : j ≫ π = p)
    (k : P ⟶ Q) (n : Q ⟶ R) [Mono n] (cut : IsPullback j k m n)
    (closed : ∀ (f : R ⟶ R) (s : E ⟶ P), f ≫ a = a →
      m ≫ f = s ≫ j ≫ m → ∃ g : R ⟶ Q, g ≫ n = f) :
    Fibration (n ≫ a) ∧ WeakEquivalence n := by
  have sq : CommSq (𝟙 P) j p π := ⟨by rw [jp,Category.id_comp]⟩
  let po := IsPushout.of_hasPushout j k
  let u := po.desc m n cut.w
  have : Mono u := po.desc_mono_of_isPullback cut
  have : Cofibration u := by rw [cofibration_iff,cof]; exact ‹Mono u›
  have ht : trivialCofibrations C (pushout.inr j k) := by
    rw [← fibrations_llp]
    exact (fibrations C).llp.of_isPushout po.flip (by rw [fibrations_llp]; exact mem_trivialCofibrations _)
  obtain ⟨_,_⟩ := (mem_trivialCofibrations_iff _).mp ht
  have w : j ≫ sq.lift ≫ j ≫ m = k ≫ n := by
    rw [← Category.assoc,sq.fac_left,Category.id_comp,cut.w]
  let g := po.desc (sq.lift ≫ j ≫ m) n w
  have over : g ≫ a = u ≫ a := by
    apply po.hom_ext
    · dsimp only [g,u]
      rw [← Category.assoc, ← Category.assoc _ (po.desc m n cut.w),
        po.inl_desc,po.inl_desc,Category.assoc,Category.assoc,base,← Category.assoc j,jp,
        ← Category.assoc,sq.fac_right]
    · dsimp only [g,u]
      rw [← Category.assoc,← Category.assoc _ (po.desc m n cut.w),po.inr_desc,po.inr_desc]
  have fixed : pushout.inr j k ≫ g = pushout.inr j k ≫ u :=
    (po.inr_desc _ _ _).trans (po.inr_desc _ _ _).symm
  obtain ⟨f,hf,fa,wf⟩ := deform a u (pushout.inr j k) g over fixed
  have m_f : m ≫ f = sq.lift ≫ j ≫ m := by
    calc
      _ = (pushout.inl j k ≫ u) ≫ f := by rw [show pushout.inl j k ≫ u = m from po.inl_desc _ _ _]
      _ = _ := by rw [Category.assoc,hf]; exact po.inl_desc _ _ _
  have n_f : n ≫ f = n := by
    calc
      _ = (pushout.inr j k ≫ u) ≫ f := by rw [show pushout.inr j k ≫ u = n from po.inr_desc _ _ _]
      _ = _ := by rw [Category.assoc,hf]; exact po.inr_desc _ _ _
  obtain ⟨z,hz⟩ := closed f sq.lift fa m_f
  have zn : z ≫ n ≫ a = a := by rw [← Category.assoc,hz,fa]
  have nz : n ≫ z = 𝟙 Q := by rw [← cancel_mono n,Category.assoc,hz,n_f,Category.id_comp]
  have ret : RetractArrow (n ≫ a) a :=
    { i := Arrow.homMk n (𝟙 B) (by simp)
      r := Arrow.homMk z (𝟙 B) (by simp [zn])
      retract := by ext <;> simp [nz] }
  have nr : RetractArrow n f :=
    { i := Arrow.homMk n (𝟙 R) (by simp [n_f])
      r := Arrow.homMk z (𝟙 R) (by simp [hz])
      retract := by ext <;> simp [nz] }
  exact ⟨(fibration_iff _).mpr (of_retract ret (mem_fibrations a)),
    (weakEquivalence_iff _).mpr (of_retract nr (mem_weakEquivalences f))⟩

end RSTT.Simplicial.UniverseExtension
