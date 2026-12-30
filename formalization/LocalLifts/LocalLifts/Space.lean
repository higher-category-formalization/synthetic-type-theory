import LocalLifts.Relative
import LeanFormalizations.Quasicategories.TriangleSectionFamilies

/-!
# Spaces of witnesses

Take the actual simplicial section space over the classifying map
of a request. The extra parameter varies the entire chosen lift,
keeping all request data fixed.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open Opposite SSet HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section
universe u

namespace RSTT.Grothendieck.Dual.LocalLifts

variable {X S T K L : SSet.{u}} {p : X ⟶ S}

abbrev space (r : Request p T) := sectionSpace (project p) r.classify

def families (r : Request p T) (K : SSet.{u}) :
    (K ⟶ space r) ≃ Witness (r.pre (fst T K)) :=
  (sectionSpaceHomEquiv (project p) r.classify K).trans
    ((Equiv.subtypeEquivRight (fun f ↦ by rw [Request.classify_pre])).trans
      (comparison (r.pre (fst T K))))

theorem families_eval (r : Request p T) (s : K ⟶ space r) :
    (families r K s).hom = family (sectionSpaceHomEquiv _ _ _ s).1 := rfl

theorem families_pre (r : Request p T) (s : K ⟶ space r) (i : L ⟶ K) :
    (families r L (i ≫ s)).hom = (T ◁ i) ▷ Δ[1] ≫ (families r K s).hom := by
  rw [families_eval, families_eval, sectionSpaceHomEquiv_comp_parameter, family_pre]

/-- Even if the projection is not known to be trivial everywhere,
its restriction over the given request suffices. -/
theorem space_trivial (r : Request p T) (h : trivialKanFibrations (display r)) :
    trivialKanFibrations (terminal.from (space r)) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at h ⊢
  intro L K i hi
  have : Mono i := hi
  have m : Mono (T ◁ i) := inferInstanceAs (Mono ((tensorLeft T).map i))
  refine ⟨fun {f g} _ ↦ ?_⟩
  let a := sectionSpaceHomEquiv (project p) r.classify L f
  let b := pullback.lift a.1 (fst T L) a.2
  have sq : CommSq b (T ◁ i) (display r) (fst T K) :=
    ⟨(pullback.lift_snd _ _ _).trans (whiskerLeft_fst _ _).symm⟩
  obtain ⟨l⟩ := ((h (T ◁ i) m).sq_hasLift sq).exists_lift
  let d := pullback.fst (project p) r.classify
  have over : (l.l ≫ d) ≫ project p = fst T K ≫ r.classify := by
    rw [Category.assoc,pullback.condition,← Category.assoc,l.fac_right]
  refine ⟨⟨⟨(sectionSpaceHomEquiv _ _ _).symm ⟨_,over⟩, ?_, terminalIsTerminal.hom_ext _ _⟩⟩⟩
  apply (sectionSpaceHomEquiv _ _ _).injective
  apply Subtype.ext
  rw [sectionSpaceHomEquiv_comp_parameter, Equiv.apply_symm_apply]
  change T ◁ i ≫ l.l ≫ d = a.1
  rw [← Category.assoc, l.fac_left]
  exact pullback.lift_fst _ _ _

theorem contractible (r : Request p T) (h : trivialKanFibrations (display r)) :
    (space r).KanComplex ∧ HasSimplicialHomotopyInverse (terminal.from (space r)) := by
  have v := space_trivial r h
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at v
  refine ⟨?_, hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ v⟩
  change HomotopicalAlgebra.Fibration (terminal.from (space r))
  rw [SSet.modelCategoryQuillen.fibration_iff]
  exact fun _ _ i hi ↦ v i (SSet.modelCategoryQuillen.J_le_monomorphisms _ hi)

/-- Extend a family of witnesses, keeping the previous choice on a subset. -/
theorem relative (r : Request p T) (h : trivialKanFibrations (display r))
    (i : L ⟶ K) [Mono i] (f : L ⟶ space r) : ∃ s : K ⟶ space r, i ≫ s = f := by
  have v := space_trivial r h
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at v
  have sq : CommSq f i (terminal.from (space r)) (terminal.from K) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  obtain ⟨l⟩ := ((v i (inferInstanceAs (Mono i))).sq_hasLift sq).exists_lift
  exact ⟨l.l,l.fac_left⟩

theorem display_trivial (hp : IsCartesianFibration p) (r : Request p T) :
    trivialKanFibrations (display r) :=
  trivialKanFibrations.of_isPullback (IsPullback.of_hasPullback _ _) (project_trivial hp)

end RSTT.Grothendieck.Dual.LocalLifts
