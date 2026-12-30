import CubicalReflection.Dependent
import HornLifts.Universal

/-! The subcomplex of changes of base with coherent lifts. A simplex is
retained precisely when its own pullback has the property. The recognition
theorem uses the tests through dimension two in HTT Corollary 2.4.2.10. -/
open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial

namespace TinyInterval.Derived.Locus
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 5000

variable {E B X Y Z : SSet.{u}} (p : E ⟶ B)

theorem stable {b : X ⟶ B} (h : IsCartesianFibration (pullback.snd p b)) (k : Y ⟶ X) :
    IsCartesianFibration (pullback.snd p (k ≫ b)) :=
  isCartesianFibration_of_isPullback
    (IsPullback.of_right' (.of_hasPullback p (k ≫ b)) (.of_hasPullback p b)) h

def sieve : B.Subcomplex where
  obj d := {x | IsCartesianFibration (pullback.snd p ((SSet.yonedaEquiv (n := d.unop)).symm x))}
  map {d e} i := by
    intro x h
    change IsCartesianFibration (pullback.snd p
      ((SSet.yonedaEquiv (n := e.unop)).symm (B.map i x)))
    have eq : B.map i x = SSet.yonedaEquiv (stdSimplex.map i.unop ≫
        (SSet.yonedaEquiv (n := d.unop)).symm x) := by
      rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]; rfl
    rw [eq,Equiv.symm_apply_apply]
    exact stable p h _

theorem recognize {a : Y ⟶ E} {q : Y ⟶ X} {b : X ⟶ B}
    (s : IsPullback a q p b) [InnerFibration q] :
    (∃ c : X ⟶ sieve p, c ≫ (sieve p).ι = b) ↔ IsCartesianFibration q := by
  constructor
  · rintro ⟨c,rfl⟩
    apply (isCartesianFibration_iff_forall_stdSimplex q).mpr
    intro n _ t
    have h := (c.app _ (SSet.yonedaEquiv t)).property
    change IsCartesianFibration (pullback.snd p (SSet.yonedaEquiv.symm
      ((c ≫ (sieve p).ι).app _ (SSet.yonedaEquiv t)))) at h
    rw [← SSet.yonedaEquiv_comp,Equiv.symm_apply_apply] at h
    have ps := (IsPullback.of_hasPullback q t).paste_horiz s
    exact isCartesianFibration_of_isPullback
      (IsPullback.of_right' (by rw [Category.id_comp]; exact ps)
        (IsPullback.of_hasPullback p (t ≫ c ≫ (sieve p).ι)) (h₂₁ := 𝟙 _)) h
  · intro h
    have l : Subcomplex.range b ≤ sieve p := by
      rintro d _ ⟨x,rfl⟩
      change IsCartesianFibration (pullback.snd p ((SSet.yonedaEquiv (n := d.unop)).symm
        (b.app d x)))
      have e : b.app d x = SSet.yonedaEquiv ((SSet.yonedaEquiv (n := d.unop)).symm x ≫ b) := by
        rw [SSet.yonedaEquiv_comp,Equiv.apply_symm_apply]
      rw [e,Equiv.symm_apply_apply]
      exact isCartesianFibration_of_isPullback
        (IsPullback.of_right' (.of_hasPullback _ _) s) h
    exact ⟨Subcomplex.lift _ l,rfl⟩

/-- Return to the covariant orientation by the actual opposite equivalence. -/
abbrev names := (sieve (opFunctor.map p)).toSSet.op

def incl : names p ⟶ B :=
  opFunctor.map (sieve (opFunctor.map p)).ι ≫ (opFunctorCompOpFunctorIso.app B).hom

instance : Mono (incl p) := by unfold incl; infer_instance

theorem transfer {C D : Type*} [Category* C] [Category* D]
    {L : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R) {P : C} {U V : D} (i : U ⟶ V)
    (b : P ⟶ R.obj V) :
    (∃ c : P ⟶ R.obj U, c ≫ R.map i = b) ↔
      ∃ c : L.obj P ⟶ U, c ≫ i = (a.homEquiv _ _).symm b := by
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨(a.homEquiv _ _).symm c, (a.homEquiv_naturality_right_symm c i).symm⟩
  · rintro ⟨c,e⟩
    refine ⟨a.homEquiv _ _ c, ?_⟩
    rw [← a.homEquiv_naturality_right,e,Equiv.apply_symm_apply]

theorem dual (b : X ⟶ B) :
    (∃ c : X ⟶ names p, c ≫ incl p = b) ↔
      ∃ d : X.op ⟶ sieve (opFunctor.map p),
        d ≫ (sieve (opFunctor.map p)).ι = opFunctor.map b := by
  let A := opEquivalence.{u}.toAdjunction
  have e := transfer A (sieve (opFunctor.map p)).ι
    (A.homEquiv X _ (opFunctor.map b))
  rw [Equiv.symm_apply_apply] at e
  refine Iff.trans (exists_congr fun c => ?_) e
  rw [Adjunction.homEquiv_unit]
  change c ≫ opFunctor.map _ ≫ (opFunctorCompOpFunctorIso.app B).hom = b ↔
    c ≫ opFunctor.map _ = (opFunctorCompOpFunctorIso.app X).inv ≫ opFunctor.map (opFunctor.map b)
  rw [← Category.assoc, ← Iso.eq_comp_inv]
  exact iff_of_eq (congrArg (_ = ·) (opFunctorCompOpFunctorIso.inv.naturality b))

theorem classify {a : Y ⟶ E} {q : Y ⟶ X} {b : X ⟶ B}
    (s : IsPullback a q p b) [InnerFibration q] :
    (∃ c : X ⟶ names p, c ≫ incl p = b) ↔ IsCocartesianFibration q := by
  have := RSTT.Grothendieck.oppositeInner q
  exact (dual p b).trans (recognize _ (opEquivalence.functor.map_isPullback s))

variable [InnerFibration p]

theorem represents (b : X ⟶ B) :
    (∃ c : X ⟶ names p, c ≫ incl p = b) ↔ IsCocartesianFibration (pullback.snd p b) :=
  classify p (.of_hasPullback p b)

theorem generic : IsCocartesianFibration (pullback.snd p (incl p)) :=
  (represents p _).mp ⟨𝟙 _, Category.id_comp _⟩

omit [InnerFibration p] in
theorem unique {c d : X ⟶ names p} (h : c ≫ incl p = d ≫ incl p) : c = d :=
  (cancel_mono (incl p)).mp h

open LeanFormalizations.CompleteSegalSpaces

abbrev decode {T : Cubes.{u}} (b : T ⟶ embed.obj (coherentNerve.obj B)) :=
  (LeanFormalizations.CompleteSegalSpaces.coherentNerveAdjunction.homEquiv _ _).symm
    ((inclusion.homEquiv _ _).symm b)

abbrev display := embed.map (coherentNerve.map (incl p))

theorem cubical {T : Cubes.{u}} (b : T ⟶ embed.obj (coherentNerve.obj B)) :
    (∃ c : T ⟶ embed.obj (coherentNerve.obj (names p)), c ≫ display p = b) ↔
      IsCocartesianFibration (pullback.snd p (decode b)) :=
  (transfer inclusion _ b).trans
    ((transfer LeanFormalizations.CompleteSegalSpaces.coherentNerveAdjunction _ _).trans
      (represents p _))

end
end TinyInterval.Derived.Locus
