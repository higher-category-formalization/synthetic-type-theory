import OpenReedy.Relative
import ReedyModel.Parameter.MapPaths
import Foundation.RSTT.Simplicial.Segal.Products

/-! An ordinary Π instance of weak function extensionality. The
implication is proved under its generic hypothesis, using preservation
of trivial fibrations by dependent products. -/
namespace RSTT.Simplicial.Split.External
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

namespace Weak
variable {W U : Double.{u}}

abbrev contractions (A : TypeOver W) (C : TypeOver A.total) :=
  TypeOver.pi A (contract C)

theorem product (A : TypeOver W) (C : TypeOver A.total)
    (s : (contractions A C).Value) :
    Nonempty (contract (TypeOver.pi A C)).Value :=
  (Telescope.contractible _).mpr (pi_trivial
    ((Telescope.contractible C).mp ⟨applyAt (contract C).name s⟩))

theorem pull (A : TypeOver W) (C : TypeOver A.total) (g : Hom U W) :
    (contractions A C).pull g =
      contractions (A.pull g) (C.pull (lift A.d.p A.name g)) := by
  unfold contractions
  rw [← TypeOver.pi_pull,contract_eq,contract_eq,TypeOver.contractible_pull]

theorem instanceAt (A : TypeOver W) (C : TypeOver A.total) :
    Nonempty (arrow (contractions A C) (contract (TypeOver.pi A C))).Value := by
  let H := contractions A C
  let g := H.projection
  have v : Nonempty (H.pull g).Value := ⟨fresh H⟩
  unfold H at v
  rw [pull] at v
  apply (Telescope.forallAt _ _).mpr
  change Nonempty ((contract (TypeOver.pi A C)).pull g).Value
  rw [contract_eq,← TypeOver.contractible_pull,← TypeOver.pi_pull]
  exact product _ _ v.some

def formula (T : FamilyAt W) (Z : FamilyAt T.total) :=
  let H := T.pi (Open.Relative.contr Z)
  H.pi ((Open.Relative.contr (T.pi Z)).pull H.projection)

theorem reads {L : Open.Profile} {t : Table.{u} L}
    {n m : Nat} {B : Open.Stage n} {e : Env B m W}
    {A : Ty sig n m} {P : Ty sig n (m+1)} {T : FamilyAt W} {Z : FamilyAt T.total}
    (h : WF B.cube B.faces) (x : Named (@t) e A T)
    (y : Named (@t) (e.extend T) P Z) :
    Named (@t) e (A.weakFunext P) (formula T Z) :=
  .pi (.pi x (Open.Relative.contr_name h y))
    ((Open.Relative.contr_name h (.pi x y)).shift h _)

def realize (T : FamilyAt W) (Z : FamilyAt T.total) : (formula T Z).Value :=
  (instanceAt T.forget Z.forget).some

theorem paths (T : FamilyAt W) (Z : FamilyAt T.total) (g : Hom U W)
    (x y : ((formula T Z).pull g).Value) :
    Nonempty (((formula T Z).pull g).identity x y).Value :=
  Pasting.LocalProp.path (Pasting.LocalProp.pre
    (Pasting.LocalProp.implies (contractions T.forget Z.forget) _
      (Pasting.LocalProp.contraction (TypeOver.pi T.forget Z.forget))) g) x y

end Weak

end
end RSTT.Simplicial.Split.External
