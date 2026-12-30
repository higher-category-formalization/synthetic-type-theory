import CubicalReflection.Locus

/-! Distribution of local selection over the arrow parameter.
The classifier in this file does not include any global choice as a
constant factor. The lift at a given arrow is a dependent product over
precisely its requested endpoints. -/
open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed
open SSet HigherToposTheory MorphismProperty
open scoped Simplicial

namespace TinyInterval.Derived
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 5000

namespace Dependent
variable {E A B X Y Z : SSet.{u}} (p : E ⟶ A) (g : A ⟶ B)

def parameter (b : X ⟶ B) : input g b ⟶ X where
  app _ := ↾fun x => x.val.1
  naturality _ _ _ := rfl

theorem condition (b : X ⟶ B) : arg g b ≫ g = parameter g b ≫ b := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  exact x.property

def into {b : X ⟶ B} (x : Y ⟶ X) (a : Y ⟶ A) (h : a ≫ g = x ≫ b) : Y ⟶ input g b where
  app d := ↾fun y => ⟨(x.app d y,a.app d y),ConcreteCategory.congr_hom (NatTrans.congr_app h d) y⟩
  naturality d e i := by
    apply ConcreteCategory.hom_ext
    intro y
    apply Subtype.ext; apply Prod.ext
    · exact ConcreteCategory.congr_hom (x.naturality i) y
    · exact ConcreteCategory.congr_hom (a.naturality i) y

theorem evaluation {b : X ⟶ B} (t : X ⟶ total p g) (e : t ≫ project p g = b) :
    evaluate p g t e ≫ p = arg g b := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  exact (t.app d x.val.1).over _ _ _

/-- The parameter-relative version. No lifting assumption on p away
from the specified parameters is needed. -/
theorem relative (b : X ⟶ B)
    (hg : ∀ {Y : SSet.{u}} (k : Y ⟶ X),
      (monomorphisms SSet).rlp (pullback.snd p (arg g (k ≫ b)))) :
    (monomorphisms SSet).rlp (pullback.snd (project p g) b) := by
  intro U V i hi
  have : Mono i := hi
  constructor
  intro a k sq
  let j := liftInput g i (k ≫ b)
  let t := a ≫ pullback.fst (project p g) b
  let l := arg g (k ≫ b)
  have e : t ≫ project p g = i ≫ k ≫ b := by
    rw [Category.assoc,pullback.condition,← Category.assoc,sq.w,Category.assoc]
  have := hg k j (liftInput_mono g i _)
  let low : CommSq (pullback.lift (evaluate p g t e) j
      (show evaluate p g t e ≫ p = j ≫ l from evaluation p g t e))
      j (pullback.snd p l) (𝟙 _) :=
    ⟨by rw [pullback.lift_snd,Category.comp_id]⟩
  let v := low.lift ≫ pullback.fst p l
  have w : v ≫ p = l := by
    rw [Category.assoc,pullback.condition,← Category.assoc,low.fac_right,Category.id_comp]
  have z : j ≫ v = evaluate p g t e := by
    rw [← Category.assoc j,low.fac_left,pullback.lift_fst]
  refine ⟨⟨⟨pullback.lift (pack p g v w) k rfl, ?_,pullback.lift_snd ..⟩⟩⟩
  apply pullback.hom_ext
  · rw [Category.assoc,pullback.lift_fst]
    exact pack_evaluate p g i (k ≫ b) t e v w z
  · rw [Category.assoc,pullback.lift_snd]
    exact sq.w.symm

end Dependent

namespace Arrows
open RSTT.Grothendieck.Dual
variable {E B X Y : SSet.{u}} (p : E ⟶ B)

abbrev forget : Request.all p ⟶ (ihom Δ[1]).obj B := pullback.fst _ _
abbrev display := Dependent.project (LocalLifts.project p) (forget p)

def swap (X Y : SSet.{u}) : X ⊗ Y ⟶ Y ⊗ X :=
  CartesianMonoidalCategory.lift (CartesianMonoidalCategory.snd _ _) (CartesianMonoidalCategory.fst _ _)

theorem base (r : Request p X) :
    swap X Δ[1] ≫ uncurry (r.classify ≫ forget p) = r.base := by
  have eq : swap X Δ[1] ≫ swap Δ[1] X = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [swap]
  change swap X Δ[1] ≫ uncurry (pullback.lift (curry (swap _ _ ≫ r.base)) _ _ ≫ pullback.fst _ _) = _
  rw [pullback.lift_fst,uncurry_curry,← Category.assoc,eq,Category.id_comp]

theorem trivial (f : X ⟶ B) (h : IsCartesianFibration (pullback.snd p f)) :
    (monomorphisms SSet).rlp (pullback.snd (display p) ((ihom Δ[1]).map f)) := by
  apply Dependent.relative
  intro Y k
  let b := k ≫ (ihom Δ[1]).map f
  let r := (Request.universal p).pre (Dependent.arg (forget p) b)
  have e : r.classify = Dependent.arg (forget p) b := by
    rw [Request.classify_pre,LocalLifts.classify_universal,Category.comp_id]
  rw [← e, ← trivialKanFibrations_eq_rlp_monomorphisms]
  apply LocalLifts.display_trivial_over r f h
    (swap _ _ ≫ uncurry (Dependent.parameter (forget p) b ≫ k))
  rw [← base p r,e,Dependent.condition,Category.assoc,← uncurry_natural_right,Category.assoc]


abbrev solution (f : X ⟶ B) :=
  ∃ t, t ≫ display p = (ihom Δ[1]).map f

theorem sections (f : X ⟶ B)
    (h : (monomorphisms SSet).rlp (pullback.snd (display p) ((ihom Δ[1]).map f))) :
    solution p f := by
  rw [← trivialKanFibrations_eq_rlp_monomorphisms] at h
  obtain ⟨c,e⟩ := exists_section_of_trivialKanFibrations h
  exact ⟨c ≫ pullback.fst _ _,by
    rw [Category.assoc,pullback.condition,← Category.assoc,e,Category.id_comp]⟩

/-- Evaluate the *same* dependent section on all changed parameters.
No new choice is made when the arrow or the requested object varies. -/
def witness {f : X ⟶ B} {t} (e : t ≫ display p = (ihom Δ[1]).map f)
    (r : Request p Y) (b : Y ⊗ Δ[1] ⟶ X) (hb : b ≫ f = r.base) :
    LocalLifts.Witness r := by
  let x := curry (swap _ _ ≫ b)
  have h : r.classify ≫ forget p = x ≫ (ihom Δ[1]).map f := by
    unfold Request.classify forget
    rw [pullback.lift_fst,← hb]
    exact ((congrArg curry (Category.assoc (swap _ _) b f).symm).trans
      (curry_natural_right _ _))
  let i := Dependent.into (forget p) x r.classify h
  let l := Dependent.evaluate (LocalLifts.project p) (forget p) t e
  refine LocalLifts.comparison r ⟨i ≫ l,?_⟩
  rw [Category.assoc,Dependent.evaluation]
  rfl

theorem selection {f : X ⟶ B} {q : Y ⟶ X} {a : Y ⟶ E}
    (s : IsPullback a q p f) (h : solution p f) : Selection q := by
  obtain ⟨t,e⟩ := h
  intro T b y r
  let orig : Request p T := ⟨b ≫ f,y ≫ a,by
    rw [← Category.assoc,r,Category.assoc,Category.assoc,s.w]⟩
  let w := witness p e orig b rfl
  let l := s.lift w.hom b w.over
  have left : l ≫ a = w.hom := s.lift_fst ..
  have right : l ≫ q = b := s.lift_snd ..
  refine ⟨l,?_,right,?_⟩
  · apply s.hom_ext
    · rw [Category.assoc,left,w.target]
    · rw [Category.assoc,right,r]
  · intro u
    rw [isLocallyCartesianEdge_iff_of_isPullback s,Category.assoc,left]
    exact w.localEdges u

theorem criterion {f : X ⟶ B} {q : Y ⟶ X} {a : Y ⟶ E}
    (s : IsPullback a q p f) [InnerFibration q] :
    solution p f ↔ IsCartesianFibration q := by
  constructor
  · intro h
    have v := selection p s h
    exact (v.pointwise.isCartesianFibration_tfae.out 1 2).2 v.closed
  · intro h
    apply sections
    apply trivial
    exact isCartesianFibration_of_isPullback
      (IsPullback.of_right' (by rw [Category.id_comp]; exact IsPullback.of_hasPullback p f)
        s (h₂₁ := 𝟙 _)) h

theorem family_iff {f : X ⟶ B} {q : Y ⟶ X} {a : Y ⟶ E}
    (s : IsPullback a q p f) [InnerFibration q] :
    (monomorphisms SSet).rlp (pullback.snd (display p) ((ihom Δ[1]).map f)) ↔
      IsCartesianFibration q := by
  refine ⟨fun h => (criterion p s).mp (sections p f h), fun h => trivial p f ?_⟩
  exact isCartesianFibration_of_isPullback
    (IsPullback.of_right' (by rw [Category.id_comp]; exact IsPullback.of_hasPullback p f)
      s (h₂₁ := 𝟙 _)) h

theorem recognizes [InnerFibration p] (f : X ⟶ B) :
    (∃ c : X ⟶ Locus.names p, c ≫ Locus.incl p = f) ↔
      solution (opFunctor.map p) (opFunctor.map f) := by
  have : InnerFibration (opEquivalence.functor.map (pullback.snd p f)) := RSTT.Grothendieck.oppositeInner (pullback.snd p f)
  exact (Locus.represents p f).trans
    (criterion _ (opEquivalence.functor.map_isPullback (IsPullback.of_hasPullback p f))).symm


open LeanFormalizations.CompleteSegalSpaces
theorem nerve_iff [InnerFibration p] (f : X ⟶ B) :
    (∃ c : X ⟶ Locus.names p, c ≫ Locus.incl p = f) ↔
      IsReedyTrivialFibration (coherentNerve.map (pullback.snd (display (opFunctor.map p))
        ((ihom Δ[1]).map (opFunctor.map f)))) := by
  have : InnerFibration (opEquivalence.functor.map (pullback.snd p f)) :=
    RSTT.Grothendieck.oppositeInner _
  rw [coherentNerve_isReedyTrivialFibration_iff_rlp_monomorphisms]
  exact (Locus.represents p f).trans
    (family_iff _ (opEquivalence.functor.map_isPullback (IsPullback.of_hasPullback p f))).symm

abbrev cubical (f : X ⟶ B) := embed.map (coherentNerve.map
  (pullback.snd (display (opFunctor.map p)) ((ihom Δ[1]).map (opFunctor.map f))))

theorem square (f : X ⟶ B) :
    IsPullback (embed.map (coherentNerve.map
      (pullback.fst (display (opFunctor.map p)) ((ihom Δ[1]).map (opFunctor.map f)))))
      (cubical p f) (embed.map (coherentNerve.map (display (opFunctor.map p))))
      (embed.map (coherentNerve.map ((ihom Δ[1]).map (opFunctor.map f)))) :=
  (RSTT.Grothendieck.HornLifts.nerve_pullback (.of_hasPullback _ _)).map embed

open HomotopicalAlgebra

theorem section_of_embedded {A D : SSet.{u}} (j : A ⟶ D)
    (h : trivialFibrations _ (embed.map (coherentNerve.map j))) : ∃ s, s ≫ j = 𝟙 D := by
  let V := embed.obj (coherentNerve.obj D)
  have hc : Mono (initial.to V) := by
    rw [NatTrans.mono_iff_mono_app]
    intro i
    exact (initialIsInitial.isInitialObj ((evaluation Shapeᵒᵖ SSet.{u}).obj i) _).mono_from _
  have := (cof_iff _).mpr hc
  have : HasLiftingProperty (initial.to V) (embed.map (coherentNerve.map j)) :=
    MorphismProperty.hasLiftingProperty_of_wfs _ _ (mem_cofibrations _) h
  let sq : CommSq (initial.to _) (initial.to V) (embed.map (coherentNerve.map j)) (𝟙 V) :=
    ⟨Subsingleton.elim _ _⟩
  obtain ⟨d,e⟩ := (Locus.transfer inclusion (coherentNerve.map j) (𝟙 V)).mp
    ⟨sq.lift,sq.fac_right⟩
  have g : d ≫ coherentNerve.map j = inclusion.counit.app (coherentNerve.obj D) := by
    rw [e,Adjunction.homEquiv_counit,restrict.map_id,Category.id_comp]
  let t := inv (inclusion.counit.app (coherentNerve.obj D)) ≫ d
  have r : t ≫ coherentNerve.map j = 𝟙 _ := by rw [Category.assoc,g,IsIso.inv_hom_id]
  refine ⟨coherentNerveCompRowZeroIso.inv.app D ≫ rowZero.map t ≫
    coherentNerveCompRowZeroIso.hom.app A,?_⟩
  have nat : rowZero.map (coherentNerve.map j) ≫ coherentNerveCompRowZeroIso.hom.app D =
      coherentNerveCompRowZeroIso.hom.app A ≫ j := coherentNerveCompRowZeroIso.hom.naturality j
  rw [Category.assoc,Category.assoc,← nat,
      ← Category.assoc (rowZero.map t),← rowZero.map_comp,r,rowZero.map_id,Category.id_comp,
      coherentNerveCompRowZeroIso.inv_hom_id_app]
  rfl

theorem cubical_iff [InnerFibration p] (f : X ⟶ B) :
    (∃ c : X ⟶ Locus.names p, c ≫ Locus.incl p = f) ↔ trivialFibrations _ (cubical p f) := by
  constructor
  · intro h
    exact embed_trivial _ ((reedy_trivial _).mp ((nerve_iff p f).mp h))
  · intro h
    obtain ⟨c,e⟩ := section_of_embedded _ h
    exact (recognizes p f).mpr ⟨c ≫ pullback.fst _ _,by
      rw [Category.assoc,pullback.condition,← Category.assoc,e,Category.id_comp]⟩

theorem decoded [InnerFibration p] {T : Cubes.{u}}
    (b : T ⟶ embed.obj (coherentNerve.obj B)) :
    (∃ c : T ⟶ embed.obj (coherentNerve.obj (Locus.names p)), c ≫ Locus.display p = b) ↔
      trivialFibrations _ (cubical p (Locus.decode b)) :=
  (Locus.cubical p b).trans ((Locus.represents p _).symm.trans (cubical_iff p _))

end Arrows
end
end TinyInterval.Derived
