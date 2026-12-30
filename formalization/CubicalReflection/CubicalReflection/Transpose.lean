import CubicalReflection.Codes
import CubicalReflection.Flat
import CubicalReflection.Power

/-! The relative form of tiny transposition. The ordinary name is held
fixed, as is a prescribed witness on any subobject of the parameter. -/
open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra HigherToposTheory
namespace TinyInterval.Derived
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

def extendN : ℕ → Shape ⥤ Shape
  | 0 => 𝟭 _
  | n+1 => extendN n ⋙ Shape.extend

namespace Tiny

variable (n : ℕ)
abbrev P : Cubes.{u} ⥤ Cubes.{u} := (Functor.whiskeringLeft _ _ _).obj (extendN n).op
abbrev R : Cubes.{u} ⥤ Cubes.{u} := (extendN n).op.ran
abbrev adj : P.{u} n ⊣ R n := (extendN n).op.ranAdjunction SSet.{u}

theorem quillen : IsQuillenAdjunction (adj.{u} n) := change_quillen _

variable {U X Y E : Cubes.{u}}

/-- A bijection natural in arbitrary vertical parameters, before taking
connected components. -/
def flatEquiv (X Y : Cubes.{u}) (K : SSet.{u}) :
    ((P n).obj X ⊗ flat K ⟶ Y) ≃ (X ⊗ flat K ⟶ (R n).obj Y) :=
  (adj n).homEquiv (X ⊗ flat K) Y

theorem flat_natural {K L : SSet.{u}} (i : L ⟶ K)
    (f : (P n).obj X ⊗ flat K ⟶ Y) :
    flatEquiv n X Y L ((P n).obj X ◁ (Functor.const Shapeᵒᵖ).map i ≫ f) =
      X ◁ (Functor.const Shapeᵒᵖ).map i ≫ flatEquiv n X Y K f :=
  (adj n).homEquiv_naturality_left (X ◁ (Functor.const Shapeᵒᵖ).map i) f

theorem mono {K L : Cubes.{u}} (i : K ⟶ L) [Mono i] : Mono ((P n).map i) :=
  (NatTrans.mono_iff_mono_app _).mpr fun _ => (NatTrans.mono_iff_mono_app i).mp inferInstance _

variable (p : E ⟶ (P n).obj U)

/-- The relative display is right adjointed over the unit on ordinary codes. -/
abbrev Witness := pullback ((R n).map p) ((adj n).unit.app U)
abbrev witness := pullback.snd ((R n).map p) ((adj n).unit.app U)

/-- The classifier retains the passing names. A second display records
actual witnesses. -/
abbrev accepted := Witness n (Test.forget p)
abbrev forget := witness n (Test.forget p)

instance : Mono (forget n p) := by
  unfold forget witness
  infer_instance

theorem fibration [Fibration p] : Fibration (witness n p) := by
  have := preserve_fib (quillen n) p
  rw [fibration_iff]
  exact (fibrations _).of_isPullback (IsPullback.of_hasPullback _ _) (mem_fibrations _)

def transpose {b : X ⟶ U} (a : (P n).obj X ⟶ E) (h : a ≫ p = (P n).map b) :
    X ⟶ Witness n p :=
  pullback.lift ((adj n).homEquiv _ _ a) b (by
    rw [← (adj n).homEquiv_naturality_right,h,Adjunction.homEquiv_unit]
    exact ((adj n).unit.naturality b).symm)

def untranspose (a : X ⟶ Witness n p) : (P n).obj X ⟶ E :=
  ((adj n).homEquiv _ _).symm (a ≫ pullback.fst _ _)

theorem over (a : X ⟶ Witness n p) :
    untranspose n p a ≫ p = (P n).map (a ≫ witness n p) := by
  apply ((adj n).homEquiv _ _).injective
  rw [(adj n).homEquiv_naturality_right,untranspose,Equiv.apply_symm_apply,
    Category.assoc,pullback.condition,Adjunction.homEquiv_unit]
  exact (adj n).unit.naturality (a ≫ witness n p)

theorem classification (b : X ⟶ U) :
    (∃ c : X ⟶ accepted n p, c ≫ forget n p = b) ↔
      Test.OnCubes p ((P n).map b) := by
  rw [← Test.classification]
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨untranspose n _ c, over n _ c⟩
  · rintro ⟨a,h⟩
    exact ⟨transpose n _ a h, pullback.lift_snd ..⟩

/-- The boundary of a chosen lift over an ordinary name is kept exactly.
No uniqueness of the chosen lifts occurs in the hypothesis. -/
theorem relative [Fibration p] {K : Cubes.{u}} (i : K ⟶ X) [Mono i]
    (b : X ⟶ U) (h : Test.OnCubes p ((P n).map b))
    (a : K ⟶ Witness n p) (e : a ≫ witness n p = i ≫ b) :
    ∃ c : X ⟶ Witness n p, i ≫ c = a ∧ c ≫ witness n p = b := by
  have := mono n i
  obtain ⟨d,hd,r⟩ := Test.relift _ _ h ((P n).map i) (untranspose n p a) (𝟙 _) (by
    rw [over,e,Functor.map_comp,Category.id_comp])
  rw [Category.id_comp] at r
  refine ⟨transpose n p d r, ?_,pullback.lift_snd ..⟩
  apply pullback.hom_ext
  · unfold transpose
    rw [Category.assoc,pullback.lift_fst,← (adj n).homEquiv_naturality_left,hd,
      untranspose,Equiv.apply_symm_apply]
  · unfold transpose
    rw [Category.assoc,pullback.lift_snd]
    exact e.symm

end Tiny
end
end TinyInterval.Derived
