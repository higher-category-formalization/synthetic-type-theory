import CategoryUniverse.Derived
import CategoryUniverse.ReedyTotal

/-! Select a subobject directly in the horizontal row of the ordinary
Tarski universe. No inner fibration hypothesis on the generic display. -/
open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial
namespace RSTT.CategoryUniverse
open Simplicial.Transfer Simplicial.Transfer.Double Simplicial.Transfer.Reedy
open Simplicial.Split Simplicial.Families Simplicial.DirectedUniverse.Modal.Resolved
open World World.Categories Simplicial.DirectedUniverse.Modal.OpenCodes.Geometry
open RSTT.RezkComparison RSTT.Simplicial.Split.Classified
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 185000
set_option maxRecDepth 5100
open Grothendieck Grothendieck.HornLifts Simplicial.UniverseExtension
open Simplicial.Families.Universe TinyInterval.Derived SSet
namespace Sieve
variable {E B X Y : SSet.{u}} (p : E ⟶ B)

/-- Inner lifting is local on every simplex, including degenerate ones. -/
theorem descend {q : Y ⟶ X}
    (h : ∀ (n : ℕ) (t : Δ[n] ⟶ X), InnerFibration (pullback.snd q t)) :
    InnerFibration q := by
  constructor
  intro K L i hi
  obtain @⟨n,j,h₀,h₁⟩ := hi
  constructor
  intro a b s
  let m := pullback.lift a Λ[n+2,j].ι s.w
  have d : CommSq m Λ[n+2,j].ι (pullback.snd q b) (𝟙 _) := ⟨by simp [m]⟩
  have := (h _ b).mem _ (horn_ι_mem_innerHornInclusions h₀ h₁)
  exact ⟨⟨d.lift ≫ pullback.fst q b, by rw [← Category.assoc,d.fac_left]; simp [m],
    by rw [Category.assoc,pullback.condition,← Category.assoc,d.fac_right,Category.id_comp]⟩⟩

theorem generic : IsCocartesianFibration (pullback.snd p (Locus.incl p)) := by
  let q := opFunctor.map p
  let i := (Locus.sieve q).ι
  have test : ∀ (n : ℕ) (t : Δ[n] ⟶ (Locus.sieve q).toSSet),
      IsCartesianFibration (pullback.snd (pullback.snd q i) t) := by
    intro n t
    have a := (SSet.yonedaEquiv t).property
    change IsCartesianFibration (pullback.snd q (SSet.yonedaEquiv.symm
      (i.app _ (SSet.yonedaEquiv t)))) at a
    rw [← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply] at a
    have d := (IsPullback.of_hasPullback (pullback.snd q i) t).paste_horiz
      (IsPullback.of_hasPullback q i)
    exact isCartesianFibration_of_isPullback
      (IsPullback.of_right' (by rw [Category.id_comp]; exact d)
        (IsPullback.of_hasPullback q (t ≫ i)) (h₂₁ := 𝟙 _)) a
  have := descend (q:=pullback.snd q i) (fun n t => (test n t).1)
  have g := (Locus.recognize q (IsPullback.of_hasPullback q i)).mp ⟨𝟙 _,Category.id_comp _⟩
  obtain ⟨k,e⟩ := (Locus.dual p (Locus.incl p)).mp ⟨𝟙 _,Category.id_comp _⟩
  have d := opEquivalence.functor.map_isPullback (IsPullback.of_hasPullback p (Locus.incl p))
  exact isCartesianFibration_of_isPullback
    (IsPullback.of_right' (by rw [e]; exact d) (IsPullback.of_hasPullback q i) (h₂₁ := k)) g

theorem factor {a : Y ⟶ E} {q : Y ⟶ X} {b : X ⟶ B}
    (s : IsPullback a q p b) :
    (∃! c : X ⟶ Locus.names p, c ≫ Locus.incl p = b) ↔ IsCocartesianFibration q := by
  constructor
  · rintro ⟨c,rfl,_⟩
    exact isCocartesianFibration_of_isPullback
      (IsPullback.of_right' s (.of_hasPullback _ _)) (generic p)
  · intro h
    have : InnerFibration q := (criterion.mp h).1
    obtain ⟨c,e⟩ := (Locus.classify p s).mpr h
    exact ⟨c,e,fun _ e' => Locus.unique p (e'.trans e.symm)⟩


abbrev universeCodes := rowZero.obj (Reedy.obj Codes.U.{u})
abbrev display := rowZero.map (Reedy.map Codes.d.{u})
abbrev accepted := Locus.names display.{u}
abbrev includeCode := Locus.incl display.{u}
abbrev bundle := pullback.snd display.{u} includeCode

theorem passes : IsCocartesianFibration bundle.{u} := generic _

abbrev acceptedFamily := Family.ofCocartesian bundle.{u} passes

variable {Z : SSet.{u+1}} (a : Z ⟶ universeCodes.{u})

theorem ordinary :
    (∃! c : Z ⟶ accepted, c ≫ includeCode = a) ↔
      IsCocartesianFibration (pullback.snd display a) :=
  factor _ (IsPullback.of_hasPullback _ _)

open HomotopicalAlgebra
theorem tiny [InnerFibration (pullback.snd display a)] :
    (∃! c : Z ⟶ accepted, c ≫ includeCode = a) ↔ trivialFibrations _
      (pullback.snd (TinyInterval.Derived.Selection.project (pullback.snd display a))
        (TinyInterval.Derived.Selection.base (𝟙 Z))) := by
  let q := pullback.snd display a
  rw [ordinary,← TinyInterval.Derived.Selection.criterion]
  have h : IsPullback (𝟙 _) q q (𝟙 _) := IsPullback.of_horiz_isIso
    ⟨by rw [Category.id_comp,Category.comp_id]⟩
  exact (Locus.classify q h).symm


theorem slot_small {m n : ℕ} (y : Codes.U.{u}.level m n) :
    Small.{u} {x // Codes.d.app (m:=m) (n:=n) x = y} := by
  let F : Code.{u} m n := horns.inclusion.app y
  let pack : F.slot (Double.top m n) → {x // Codes.d.app (m:=m) (n:=n) x = y} :=
    fun z => ⟨⟨(y,⟨F,z⟩),rfl⟩,rfl⟩
  apply small_of_surjective (f:=pack)
  rintro ⟨⟨⟨v,⟨w,z⟩⟩,e⟩,rfl⟩
  change w = horns.inclusion.app v at e
  subst w
  exact ⟨z,rfl⟩

theorem point_small {V : SSet.{u+1}} {k : V ⟶ Δ[0]} {g : V ⟶ _}
    {b : Δ[0] ⟶ universeCodes.{u}} (s : IsPullback g k display b) :
    FunctorToTypes.Small.{u} V := by
  intro d
  let v : (Δ[0] : SSet.{u+1}).obj d := SSet.stdSimplex.const 0 0 _
  have uniq (x : (Δ[0] : SSet.{u+1}).obj d) : x = v :=
    SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α:=Fin 1) _ _
  let β := {x // display.app d x = b.app d v}
  have : Small.{u} β := slot_small (m:=d.unop.len) (n:=0) (b.app d v)
  let encode : V.obj d → β := fun z =>
    ⟨g.app d z, (ConcreteCategory.congr_hom (NatTrans.congr_app s.w d) z).trans
      (congrArg (b.app d) (uniq _))⟩
  apply small_of_injective (f:=encode)
  intro x y e
  apply (SSet.yonedaEquiv (X:=V) (n:=d.unop)).symm.injective
  apply s.hom_ext
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp,SSet.yonedaEquiv_comp,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact congrArg Subtype.val e
  · apply SSet.yonedaEquiv.injective
    exact (uniq _).trans (uniq _).symm

theorem small (s : (Δ[0] : SSet.{u+1}) ⟶ accepted.{u}) :
    IsEssentiallySmallQuasicategory.{u} (pullback bundle s) := by
  have h := IsPullback.of_hasPullback bundle s
  have t := isCocartesianFibration_of_isPullback h passes
  have := (criterion.mp t).1
  exact ⟨_,point_small (h.paste_horiz (.of_hasPullback display.{u} includeCode)),
    quasicategory_of_innerFibration (pullback.snd bundle s),𝟙 _,SSet.categoricalEquivalences.id_mem _⟩

theorem exists_classifier : ∃ F : accepted.{u} ⟶ catInfinity.{u}, Nonempty (Presents bundle F) :=
  (large_iff acceptedFamily).mpr small

def classifier : accepted.{u} ⟶ catInfinity.{u} := exists_classifier.choose

def compares : Straightening.Comparison bundle.{u} classifier :=
  ((presentation_iff passes).mp exists_classifier.choose_spec).some

def internal : Hom (nerve accepted.{u}) codes.{u} := ReedyTotal.name classifier

theorem classified {V : SSet.{u+1}} {q : V ⟶ Z} {k : V ⟶ _} (s : IsPullback k q display a)
    (f : Z ⟶ accepted.{u}) (e : f ≫ includeCode = a) :
    Nonempty (Straightening.Comparison q (f ≫ classifier)) := by
  subst a
  exact compares.baseChange (IsPullback.of_right' s (IsPullback.of_hasPullback _ _))

theorem recover {V : SSet.{u+1}} {q : V ⟶ Z} {k : V ⟶ _} (s : IsPullback k q display a)
    (f : Z ⟶ accepted.{u}) (e : f ≫ includeCode = a) (F : Z ⟶ catInfinity.{u}) :
    Nonempty (Presents q F) ↔ AreHomotopic (f ≫ classifier) F := by
  obtain ⟨c⟩ := classified a s f e
  exact (presentation_iff c.fib).trans c.homotopic_iff.symm

end Sieve
end
end RSTT.CategoryUniverse
