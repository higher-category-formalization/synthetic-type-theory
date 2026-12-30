import Reedy.Left

/-! The trivial-family clause of RS A.4. This only uses that products
of horizontal monomorphisms have monic pushout product. -/
open CategoryTheory Limits MonoidalCategory Opposite MorphismProperty
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces

namespace RSTT.Simplicial.Transfer.Reedy
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false

open MonoidalClosed Double RSTT.Simplicial.Families

theorem corner_trivial {K L : SSet.{u}} (i : K ⟶ L) [Mono i]
    {E P : BisimplicialSet.{u}} {p : E ⟶ P} (hp : IsReedyTrivialFibration p)
    (s : internalHom.PullbackObjObj (verticallyDiscrete.map i) p) :
    IsReedyTrivialFibration s.π := by
  apply (corner_test s).mpr
  intro U V h _
  let k := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i h
  have : Mono k.ι := SSet.mono_pushoutProduct k
  exact (isReedyTrivialFibration_iff_relativeHorizontalRestriction_mono p).mp hp k.ι

theorem shape_trivial {I : Cube sig} {D F : Shape I} (i : Shape.Inclusion theory D F)
    {E P : Double.{u}} {p : Hom E P} (hp : IsReedyTrivialFibration (map p)) :
    IsReedyTrivialFibration (map (Extension.display (horizontal (inclusion i)) p)) := by
  have : Mono (weight.{u} (inclusion i)) := by
    apply (NatTrans.mono_iff_mono_app _).mpr
    intro j
    apply (mono_iff_injective _).mpr
    intro x y h
    have h₁ := congrArg ULift.down h
    have h₂ := congrArg Subtype.val h₁
    exact ULift.ext (Subtype.ext h₂)
  exact (trivial_iso (displayIso (inclusion i) p)).mpr
    (corner_trivial _ hp (corner (inclusion i) p))

open Families.Extension

/-- A.17 at the level of display maps, with an arbitrary boundary name. -/
theorem extension_trivial {I : Cube sig} {D F : Shape I} {i : Shape.Inclusion theory D F}
    {E P W : Double.{u}} {p : Hom E P} (hp : IsReedyTrivialFibration (map p))
    {a : Hom (prod W (horiz (shape F))) P}
    (b : Sec p (a.comp (base W (horizontal (inclusion i))))) :
    IsReedyTrivialFibration (map (Sec.drop (display (horizontal (inclusion i)) p)
      (name (i := horizontal (inclusion i)) b))) := by
  have h := shape_trivial i hp
  rw [isReedyTrivialFibration_iff_rlp_monomorphisms] at h ⊢
  exact (MorphismProperty.monomorphisms _).rlp.of_isPullback (context _ _) h

end
end RSTT.Simplicial.Transfer.Reedy
