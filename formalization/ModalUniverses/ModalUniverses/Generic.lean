import ModalUniverses.WellFormed
import ModalUniverses.Program

/-! Keep the endomorphism slot in the signature while checking the
generic naturality square. Specialization at the constant map is an
interpretation of signatures, including the slot for the proof. -/
namespace RSTT.ModalSTT.Universe

inductive Generic : ModalTheory where
| input {j} : WithNatural (.atom 7) j → Generic j
| map : Generic (.m next last (.atom 7))

theorem regularGeneric : Regular Generic := by
  have d : Data Generic :=
    ⟨.hyp (.input (.prior (.base .s))),.hyp (.input (.prior (.base .points))),
      .hyp (.input (.prior .operation))⟩
  intro j h
  cases h with
  | input v =>
    cases v with
    | prior v => exact presupposes (regularTest _ v) (fun _ t => .input (.prior t))
    | square => exact d.square_typed (.hyp .map)
  | map => exact Derives.pull (.ext d.c d.a) d.c (.drop d.c d.a) d.a

def specializeMap (i : Nat) : Raw := if i = 7 then constant else .atom i

theorem specializeTheory : Interprets Generic (WithNatural constant) specializeMap := by
  intro j h
  cases h with
  | map => exact parameters.constant_typed.weaken (fun _ => WithNatural.prior)
  | input v =>
    cases v with
    | square => exact Derives.hyp WithNatural.square
    | prior p =>
      cases p with
      | operation => exact Derives.hyp (WithNatural.prior Test.operation)
      | base b =>
        cases b with
        | u => exact Derives.hyp (WithNatural.prior (.base Signature.u))
        | s => exact Derives.hyp (WithNatural.prior (.base Signature.s))
        | el => exact Derives.hyp (WithNatural.prior (.base Signature.el))
        | points => exact Derives.hyp (WithNatural.prior (.base Signature.points))
        | inclusion => exact Derives.hyp (WithNatural.prior (.base Signature.inclusion))

end RSTT.ModalSTT.Universe

namespace RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.CodesModel
open RSTT.ModalSTT
universe u

theorem typed_square (f : Val poly.{u}) (k : Val atLast.{u}) :
    Models Universe.Generic (env f k) := by
  intro j h
  cases h with
  | input v => exact generic_square f k _ v
  | map =>
    simp only [Fact.map,more_eq,last_eq]
    exact Holds.m _ _ k

theorem specializes (f : Val poly.{u}) :
    Models Universe.Generic (eval (env f special) ∘ Universe.specializeMap) :=
  World.restrict Universe.specializeTheory (specialized f)

end RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.CodesModel
