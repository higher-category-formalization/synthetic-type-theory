import ModalUniverses.CatMapping
import ReedyModel.General

/-! Exponentiation by an arbitrary domain preserves Rezk types.
Interchange the parameter with each finite test before lifting. -/
open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial
namespace RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.Categories
open RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Double
open RSTT.Simplicial.Transfer.Reedy RSTT.Simplicial.Families RSTT.Simplicial.Split
open RSTT.RezkComparison RSTT.Simplicial.Split.Classified
open RSTT.Simplicial.Split.External.Native
open Lock Rules OpenCodes.Geometry
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 5400
namespace Exponent
variable {P U V K L X : BisimplicialSet.{u}}

def swap (L K U : BisimplicialSet.{u}) : L ⊗ (K ⊗ U) ⟶ K ⊗ (L ⊗ U) :=
  CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.fst _ _)
    (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
      (CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.snd _ _))

def exchange (a : U ⟶ (ihom L).obj ((ihom K).obj X)) :
    K ⊗ U ⟶ (ihom L).obj X :=
  MonoidalClosed.curry (swap L K U ≫ MonoidalClosed.uncurry (MonoidalClosed.uncurry a))

def transpose (a : K ⊗ U ⟶ (ihom L).obj X) : U ⟶ (ihom L).obj ((ihom K).obj X) :=
  MonoidalClosed.curry (MonoidalClosed.curry (swap K L U ≫ MonoidalClosed.uncurry a))

theorem exchange_transpose (a : K ⊗ U ⟶ (ihom L).obj X) : exchange (transpose a) = a := by
  rw [exchange,transpose,MonoidalClosed.uncurry_curry,MonoidalClosed.uncurry_curry]
  exact MonoidalClosed.curry_uncurry a

theorem injective {a b : U ⟶ (ihom L).obj ((ihom K).obj X)}
    (e : exchange a = exchange b) : a = b := by
  have r (a : U ⟶ (ihom L).obj ((ihom K).obj X)) : transpose (exchange a) = a := by
    rw [transpose,exchange,MonoidalClosed.uncurry_curry]
    exact (congrArg MonoidalClosed.curry (MonoidalClosed.curry_uncurry
      (MonoidalClosed.uncurry a))).trans (MonoidalClosed.curry_uncurry a)
  exact (r a).symm.trans ((congrArg transpose e).trans (r b))

theorem parameter (a : V ⟶ (ihom L).obj ((ihom K).obj X)) (j : U ⟶ V) :
    exchange (j ≫ a) = K ◁ j ≫ exchange a := by
  rw [exchange,exchange,MonoidalClosed.uncurry_natural_left,MonoidalClosed.uncurry_natural_left,
    ← MonoidalClosed.curry_natural_left]
  rfl

theorem weight (a : U ⟶ (ihom L).obj ((ihom K).obj X)) (i : P ⟶ L) :
    exchange (a ≫ (pre i).app _) = exchange a ≫ (pre i).app _ := by
  apply MonoidalClosed.uncurry_injective
  rw [exchange,MonoidalClosed.uncurry_curry,MonoidalClosed.uncurry_pre_app,
    MonoidalClosed.uncurry_natural_left,MonoidalClosed.uncurry_pre_app,
    exchange,MonoidalClosed.uncurry_curry]
  rfl

theorem preserve (K : BisimplicialSet.{u}) (i : P ⟶ L)
    (h : IsReedyTrivialFibration ((pre i).app X)) :
    IsReedyTrivialFibration ((pre i).app ((ihom K).obj X)) := by
  apply (isReedyTrivialFibration_iff_rlp_monomorphisms _).mpr
  intro U V j hj
  have : Mono j := hj
  have : Mono (K ◁ j) := by
    apply (NatTrans.mono_iff_mono_app _).mpr
    intro m
    apply (NatTrans.mono_iff_mono_app _).mpr
    intro n
    apply (mono_iff_injective _).mpr
    intro x y e
    have h₁ : Mono (j.app m) := (NatTrans.mono_iff_mono_app j).mp inferInstance m
    have h₂ : Mono ((j.app m).app n) := (NatTrans.mono_iff_mono_app _).mp h₁ n
    change (x.1, ((j.app m).app n) x.2) = (y.1, ((j.app m).app n) y.2) at e
    exact Prod.ext (Prod.mk.inj e).1
      ((mono_iff_injective _).mp h₂ (Prod.mk.inj e).2)
  have := (isReedyTrivialFibration_iff_rlp_monomorphisms _).mp h (K ◁ j) inferInstance
  refine ⟨fun {a b} s => ?_⟩
  have t : CommSq (exchange a) (K ◁ j) ((pre i).app X) (exchange b) :=
    ⟨by rw [← weight,← parameter,s.w]⟩
  exact ⟨⟨transpose t.lift,injective (by rw [parameter,exchange_transpose,t.fac_left]),
    injective (by rw [weight,exchange_transpose,t.fac_right])⟩⟩

theorem complete (K : BisimplicialSet.{u}) (h : IsCompleteSegalSpaceSpec X) :
    IsCompleteSegalSpaceSpec ((ihom K).obj X) :=
  let s := (a25 _).mp h
  (a25 _).mpr ⟨ihom_fibrant _ s.1,preserve K _ s.2.1,preserve K _ s.2.2⟩

end Exponent
end
end RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.Categories
