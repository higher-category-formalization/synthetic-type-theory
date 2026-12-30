import SpaceBridge.Transport
import DirectedInverse.Theorem
import LeanFormalizations.CompleteSegalSpaces.BisimplicialReedyTrivialLifting

/-! Simplicial sections as a functor in the family. -/
open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial
namespace RSTT.Simplicial.DiagramTransport
open SpaceBridge Transfer Transfer.Reedy DirectedUniverse
open Transfer.Double Families Split
noncomputable section
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4500
open CartesianMonoidalCategory MonoidalClosed
namespace Sections

variable {X Y Z B D T V : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B} {r : Z ⟶ B}
  {g : D ⟶ B}

abbrev run (s : T ⟶ sectionSpace p g) := (sectionSpaceHomEquiv p g _ s).val

theorem over (s : T ⟶ sectionSpace p g) : run s ≫ p = fst D T ≫ g :=
  (sectionSpaceHomEquiv p g _ s).property

theorem pre (i : V ⟶ T) (s : T ⟶ sectionSpace p g) :
    run (i ≫ s) = D ◁ i ≫ run s := by
  change uncurry ((i ≫ s) ≫ _) = _ ≫ uncurry (s ≫ _)
  rw [Category.assoc,uncurry_natural_left]

theorem ext {s t : T ⟶ sectionSpace p g} (h : run s = run t) : s = t :=
  (sectionSpaceHomEquiv p g _).injective (Subtype.ext h)

def post (g : D ⟶ B) (f : X ⟶ Y) (h : f ≫ q = p) :
    sectionSpace p g ⟶ sectionSpace q g :=
  (sectionSpaceHomEquiv _ _ _).symm ⟨run (𝟙 _) ≫ f,by rw [Category.assoc,h,over]⟩

theorem apply_post (s : T ⟶ sectionSpace p g) (f : X ⟶ Y) (h : f ≫ q = p) :
    run (s ≫ post g f h) = run s ≫ f := by
  rw [pre]
  have h₁ : run (post g f h) = run (𝟙 _) ≫ f := by
    rw [run,post,Equiv.apply_symm_apply]
  rw [h₁, ← Category.assoc, ← pre, Category.comp_id]

theorem triv (g : D ⟶ B) {f : X ⟶ Y} (h : f ≫ q = p)
    (hf : (monomorphisms SSet).rlp f) : (monomorphisms SSet).rlp (post g f h) := by
  intro K L j hj
  have : Mono j := hj
  constructor
  intro a b sq
  have s : CommSq (run a) (D ◁ j) f (run b) :=
    ⟨by rw [← apply_post a f h,sq.w,pre]⟩
  have hi : Mono (D ◁ j) := by
    constructor
    intro Z a b e
    apply CartesianMonoidalCategory.hom_ext
    · simpa using congrArg (· ≫ fst D L) e
    · apply (cancel_mono j).mp
      simpa using congrArg (· ≫ snd D L) e
  obtain ⟨l⟩ := ((hf _ hi).sq_hasLift s).exists_lift
  let z : L ⟶ sectionSpace p g := (sectionSpaceHomEquiv _ _ _).symm
    ⟨l.l, by simpa only [Category.assoc,h] using (congrArg (· ≫ q) l.fac_right).trans (over b)⟩
  have hz : run z = l.l := by unfold z; rw [run,Equiv.apply_symm_apply]
  refine ⟨⟨⟨z,ext ?_,ext ?_⟩⟩⟩
  · rw [pre,hz,l.fac_left]
  · rw [apply_post,hz,l.fac_right]

open scoped SSet.modelCategoryQuillen

theorem weak {f : X ⟶ Y} (h : (monomorphisms SSet).rlp f) : W f := by
  have : Fibration f := (fibration_iff f).mpr
    (MorphismProperty.antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ h)
  exact (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration f).mp h

theorem comp (g : D ⟶ B) {f : X ⟶ Y} {k : Y ⟶ Z} (h : f ≫ q = p) (e : k ≫ r = q) :
    post g f h ≫ post g k e = post g (f ≫ k) (by rw [Category.assoc,e,h]) := by
  apply ext
  rw [apply_post,← Category.id_comp (post g f h),apply_post,Category.assoc]
  exact (apply_post (𝟙 _) _ _).symm.trans (by rw [Category.id_comp])

theorem id (g : D ⟶ B) (p : X ⟶ B) : post g (𝟙 _) (Category.id_comp p) = 𝟙 _ := by
  apply ext
  simpa using apply_post (𝟙 (sectionSpace p g)) _ (Category.id_comp p)

theorem restrict_triv {E F : BisimplicialSet.{u}} {f : E ⟶ F} (hf : IsReedyTrivialFibration f) :
    (monomorphisms SSet).rlp (rowZero.map f) := by
  intro K L j hj
  apply (verticallyDiscreteAdjRowZero.hasLiftingProperty_iff j f).mp
  apply (isReedyTrivialFibration_iff_rlp_monomorphisms f).mp hf
  have : Mono j := hj
  exact inferInstanceAs (Mono (verticallyDiscrete.map j))

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

/-- Brown's graph argument in the slice. Both projections from the
factorization are trivial fibrations, so this only uses the right
lifting property of sections, with no fibrancy premise on D. -/
theorem brown {A E F : BisimplicialSet.{u}} {a : E ⟶ A} {b : F ⟶ A} {f : E ⟶ F}
    (ha : IsReedyFibration a) (hb : IsReedyFibration b)
    (hf : diagramWeakEquivalences SimplexCategoryᵒᵖ SSet f) (h : f ≫ b = a)
    (g : D ⟶ rowZero.obj A) :
    W (post (p := rowZero.map a) (q := rowZero.map b) g (rowZero.map f)
      (by rw [← Functor.map_comp,h])) := by
  obtain ⟨M,c⟩ := compatible.{u}
  let _ := M
  have := (c.fib _).mpr ha
  have := (c.fib _).mpr hb
  have : WeakEquivalence f := by rwa [weakEquivalence_iff,c.weak]
  let P := factorizationData (trivialCofibrations _) (fibrations _)
    (pullback.lift (𝟙 E) f (by rw [Category.id_comp,h]))
  have := (mem_trivialCofibrations_iff _).mp P.hi |>.2
  have := (fibration_iff _).mpr P.hp
  let l := P.p ≫ pullback.fst a b
  let r := P.p ≫ pullback.snd a b
  have hl : P.i ≫ l = 𝟙 _ := by unfold l; rw [← Category.assoc,P.fac,pullback.lift_fst]
  have hr : P.i ≫ r = f := by unfold r; rw [← Category.assoc,P.fac,pullback.lift_snd]
  have : WeakEquivalence l := weakEquivalence_of_precomp_of_fac hl
  have : WeakEquivalence r := weakEquivalence_of_precomp_of_fac hr
  have hl' := restrict_triv ((c.triv l).mp ((mem_trivialFibrations_iff l).mpr
    ⟨inferInstance,inferInstance⟩))
  have hr' := restrict_triv ((c.triv r).mp ((mem_trivialFibrations_iff r).mpr
    ⟨inferInstance,inferInstance⟩))
  let t := rowZero.map l ≫ rowZero.map a
  have e : rowZero.map r ≫ rowZero.map b = t := by
    unfold t r l
    rw [← Functor.map_comp, ← Functor.map_comp,Category.assoc,Category.assoc,pullback.condition]
  have d : rowZero.map P.i ≫ t = rowZero.map a := by
    unfold t
    rw [← Category.assoc,← Functor.map_comp,hl,rowZero.map_id,Category.id_comp]
  have wi : W (post g (rowZero.map P.i) d) := by
    apply simplicialGeometricWeakEquivalences.of_postcomp _ _
      (weak (triv g (show rowZero.map l ≫ rowZero.map a = t from rfl) hl'))
    rw [comp g d rfl]
    simp only [← Functor.map_comp,hl,rowZero.map_id,id]
    exact simplicialGeometricWeakEquivalences.of_isIso _
  have w := simplicialGeometricWeakEquivalences.comp_mem _ _ wi (weak (triv g e hr'))
  rw [comp g d e] at w
  simpa only [← Functor.map_comp,hr] using w

end Sections

end
end RSTT.Simplicial.DiagramTransport
