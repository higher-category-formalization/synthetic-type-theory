import CategoryUniverse.Representation
import HornLifts.Output

/-! The internal exponential represents *all* simplices in the ordinary
functor category, with a computation rule for evaluation. -/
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
open Grothendieck Grothendieck.HornLifts
open Simplicial.Split.External
open Simplicial.SpaceBridge
namespace Diagrams
open Transport (context)
variable (B : SSet.{u+1}) {K : SSet.{u+1}}

abbrev diagrams := Double.power (context B) codes.{u}

theorem complete : IsCompleteSegalSpaceSpec (Reedy.obj (diagrams B)) :=
  of_iso (Simplicial.SpaceFamilies.Power.comparison _ _) (Exponent.complete _ (Categories.complete _))

def internal : Fam empty.{u+1} := CodesModel.closed (diagrams B) (complete B).1.1

abbrev source := rowZero.obj (Reedy.obj (diagrams B))
abbrev target := functorSimplicialSet B catInfinity.{u}

def flip : Hom (context (B ⊗ K)) (Double.prod (context K) (context B)) :=
  ⟨fun z => (z.2,z.1),fun _ _ _ => rfl⟩

def unflip : Hom (Double.prod (context K) (context B)) (context (B ⊗ K)) :=
  ⟨fun z => (z.2,z.1),fun _ _ _ => rfl⟩

def ev : Hom (context K) (diagrams B) ≃ Hom (context (B ⊗ K)) codes.{u} where
  toFun f := (Double.uncurry f).comp (flip B)
  invFun g := Double.curry (g.comp (unflip B))
  left_inv f := Double.curry_uncurry f
  right_inv g := by
    dsimp only
    rw [Double.uncurry_curry]
    rfl

def input : Hom (context K) (diagrams B) ≃ (K ⟶ source B) :=
  Equiv.ofBijective Transport.row ⟨fun _ _ => Transport.faithful, Transport.liftRow⟩

def corr : (K ⟶ source B) ≃ (K ⟶ target B) :=
  (input B).symm.trans ((ev B).trans ((Elements.names _).trans
    ((ihom.adjunction B).homEquiv _ _)))

theorem apply_row (s : Hom (context K) (diagrams B)) :
    corr B (Transport.row s) = MonoidalClosed.curry (Elements.names _ (ev B s)) :=
  congrArg (fun z => MonoidalClosed.curry (Elements.names _ (ev B z)))
    ((input B).symm_apply_apply s)

theorem natural {T : SSet.{u+1}} (j : T ⟶ K) (f : K ⟶ source B) :
    corr B (j ≫ f) = j ≫ corr B f := by
  obtain ⟨s,rfl⟩ := Transport.liftRow (X := diagrams B) f
  let i : Hom (context T) (context K) :=
    ⟨fun {m _} x => j.app (op ⦋m⦌) x,fun p _ x =>
      ConcreteCategory.congr_hom (j.naturality (write p).op) x⟩
  change corr B (Transport.row (s.comp i)) = _
  rw [apply_row,apply_row,← MonoidalClosed.curry_natural_left]
  rfl

def comparison : source B ≅ target B where
  hom := corr B (𝟙 _)
  inv := (corr B).symm (𝟙 _)
  hom_inv_id := by
    apply (corr B).injective
    rw [natural,Equiv.apply_symm_apply,Category.comp_id]
  inv_hom_id := by
    rw [← natural,Category.comp_id,Equiv.apply_symm_apply]

theorem evaluates (s : Hom (context K) (diagrams B)) :
    MonoidalClosed.uncurry (Transport.row s ≫ (comparison B).hom) =
      Elements.names _ (ev B s) := by
  change MonoidalClosed.uncurry (_ ≫ corr B (𝟙 _)) = _
  rw [← natural,Category.comp_id,apply_row,MonoidalClosed.uncurry_curry]

end Diagrams
end
end RSTT.CategoryUniverse
