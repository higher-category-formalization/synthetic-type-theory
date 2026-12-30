import CubicalReflection.Columns

/-! Relative tiny transposition on the actual dependent family of
choices. The orientation is Cartesian on opposite simplicial sets.
The displayed family remembers only an arrow, an endpoint and its lift. -/
open CategoryTheory Limits Opposite MonoidalCategory HomotopicalAlgebra
open SSet HigherToposTheory
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial

namespace TinyInterval.Derived
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 5000

namespace Tiny
variable {U V W : Cubes.{u}} (p : V ⟶ power.obj U)
theorem sliced (b : W ⟶ U) (h : trivialFibrations _ (pullback.snd p (power.map b))) :
    trivialFibrations _ (pullback.snd (witness 1 p) b) := by
  have t := (right_iff _).mpr h
  let s := (IsPullback.of_hasPullback p (power.map b)).map right
  have r := (IsPullback.of_hasPullback (witness 1 p) b).paste_horiz
    (IsPullback.of_hasPullback (right.map p) (tiny.unit.app U))
  rw [show b ≫ tiny.unit.app U = tiny.unit.app W ≫ right.map (power.map b) from
    tiny.unit.naturality b] at r
  exact (trivialFibrations _).of_isPullback (IsPullback.of_right' r s) t

theorem section_of_trivial {A B : Cubes.{u}} (d : A ⟶ B)
    (h : trivialFibrations _ d) : ∃ c, c ≫ d = 𝟙 _ := by
  have hc : Mono (initial.to B) := by
    rw [NatTrans.mono_iff_mono_app]
    intro i
    exact (initialIsInitial.isInitialObj ((evaluation Shapeᵒᵖ SSet.{u}).obj i) _).mono_from _
  have := (cof_iff _).mpr hc
  have : HasLiftingProperty (initial.to B) d :=
    MorphismProperty.hasLiftingProperty_of_wfs _ _ (mem_cofibrations _) h
  let sq : CommSq (initial.to _) (initial.to B) d (𝟙 B) := ⟨Subsingleton.elim _ _⟩
  exact ⟨sq.lift,sq.fac_right⟩

end Tiny

namespace Selection
open Columns Locus
variable {E B X : SSet.{u}} (p : E ⟶ B)

/-- The input is a single interval in the very same cubical model. -/
abbrev data := present.map (Arrows.display (opFunctor.map p))
abbrev display := pullback.snd (data p) (powerIso B.op).hom
abbrev project := Tiny.witness 1 (display p)
abbrev base (f : X ⟶ B) := present.map (opFunctor.map f)
abbrev arrows (f : X ⟶ B) := present.map ((ihom Δ[1]).map (opFunctor.map f))

variable [InnerFibration p]

theorem extension (f : X ⟶ B) (h : ∃ c : X ⟶ names p, c ≫ incl p = f) :
    trivialFibrations _ (pullback.snd (project p) (base f)) := by
  apply Tiny.sliced
  have t := (Arrows.cubical_iff p f).mp h
  have s := (IsPullback.of_hasPullback (display p) (power.map (base f))).paste_horiz
    (IsPullback.of_hasPullback (data p) (powerIso B.op).hom)
  unfold base at s
  rw [power_natural] at s
  exact (trivialFibrations _).of_isPullback (IsPullback.of_right' s (Arrows.square p f)) t

/-- Extract a family over the arrow power from a transposed section. -/
abbrev Chosen (f : X ⟶ B) := ∃ c, c ≫ project p = base f

omit [InnerFibration p] in
theorem untranspose (f : X ⟶ B) (h : Chosen p f) :
    ∃ c, c ≫ data p = arrows f := by
  obtain ⟨c,e⟩ := h
  let a := Tiny.untranspose 1 (display p) c
  have he : a ≫ display p = power.map (base f) := (Tiny.over _ _ _).trans (congrArg power.map e)
  refine ⟨(powerIso X.op).inv ≫ a ≫ pullback.fst _ _,?_⟩
  rw [Category.assoc,Category.assoc,pullback.condition,← Category.assoc a,he]
  unfold base arrows
  rw [power_natural,Iso.inv_hom_id_assoc]

theorem recover (f : X ⟶ B) (h : Chosen p f) : ∃ c : X ⟶ names p, c ≫ incl p = f := by
  obtain ⟨a,e⟩ := untranspose p f h
  let k := Arrows.display (opFunctor.map p)
  let j := (ihom Δ[1]).map (opFunctor.map f)
  change a ≫ present.map k = present.map j at e
  apply (Arrows.recognizes p f).mpr
  refine ⟨(counit _).inv ≫ Locus.recover.map a ≫ (counit _).hom,?_⟩
  rw [Category.assoc,Category.assoc,← natural,← Category.assoc (Locus.recover.map a),
      ← Locus.recover.map_comp,e,natural,Iso.inv_hom_id_assoc]

omit [InnerFibration p] in
theorem choose (f : X ⟶ B) (h : trivialFibrations _ (pullback.snd (project p) (base f))) :
    Chosen p f := by
  obtain ⟨c,e⟩ := Tiny.section_of_trivial _ h
  exact ⟨c ≫ pullback.fst _ _,by
    rw [Category.assoc,pullback.condition,← Category.assoc,e,Category.id_comp]⟩

theorem criterion (f : X ⟶ B) :
    (∃ c : X ⟶ names p, c ≫ incl p = f) ↔
      trivialFibrations _ (pullback.snd (project p) (base f)) :=
  ⟨extension p f,fun h => recover p f (choose p f h)⟩

theorem iff_cocartesian (f : X ⟶ B) :
    Chosen p f ↔ IsCocartesianFibration (pullback.snd p f) :=
  ⟨fun h => (represents p f).mp (recover p f h),
    fun h => choose p f (extension p f ((represents p f).mpr h))⟩

theorem arbitrary {T : Cubes.{u}} (b : T ⟶ present.obj B) :
    (∃ c : T ⟶ present.obj (names p), c ≫ Locus.display p = b) ↔
      trivialFibrations _ (pullback.snd (project p) (base (decode b))) :=
  (cubical p b).trans ((represents p _).symm.trans (criterion p _))

/-- A relative lift keeps the chosen boundary literally. The input can
be an arbitrary mono of cubical diagrams in the same value universe. -/
theorem relative (f : X ⟶ B) (h : Chosen p f)
    {V W : Cubes.{u}} (i : V ⟶ W) [Mono i] (b : W ⟶ present.obj X.op)
    (a : V ⟶ Tiny.Witness 1 (display p)) (e : a ≫ project p = i ≫ b ≫ base f) :
    ∃ t, i ≫ t = a ∧ t ≫ project p = b ≫ base f := by
  have t := extension p f (recover p f h)
  have := (cof_iff i).mpr inferInstance
  have : HasLiftingProperty i (pullback.snd (project p) (base f)) :=
    MorphismProperty.hasLiftingProperty_of_wfs _ _ (mem_cofibrations _) t
  let j := pullback.lift a (i ≫ b) (e.trans (Category.assoc _ _ _).symm)
  let s : CommSq j i (pullback.snd (project p) (base f)) b := ⟨pullback.lift_snd ..⟩
  exact ⟨s.lift ≫ pullback.fst _ _,by rw [← Category.assoc,s.fac_left]; exact pullback.lift_fst ..,
    by rw [Category.assoc,pullback.condition,← Category.assoc,s.fac_right]⟩

theorem universal :
    trivialFibrations _ (pullback.snd (project p) (base (incl p))) :=
  extension _ _ ⟨𝟙 _,Category.id_comp _⟩

end Selection
end
end TinyInterval.Derived
