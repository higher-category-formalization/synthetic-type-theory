import FamilyTransfer.FinStar.Transport
import FamilyTransfer.YonedaComparison.Ordinary

/-!
# Ordinary Yoneda for the underlying family of Fin_*

The two inverse laws use the checked programs of 'YonedaComparison'.
The generic element of the underlying family is 1 ∈ ⟨1⟩. It corresponds
to the identity arrow under the representation.
-/

namespace RSTT.Simplicial.Transfer.FinStar
open NerveYoneda NerveYoneda.Family Families.LiftComparison
open Families.LiftComparison.Representable (pointAt)
open Families.LiftComparison.OrdinaryYoneda (encode)
open YonedaComparison YonedaComparison.Program

universe r
variable {F : Family.{0,0,r} C}

/-- A transformation out of the underlying family is read at its generic point. -/
def evaluate (g : NatMap underlying F) : F.obj 1 := g.app 1 (1 : V 1)

def extend (a : F.obj 1) : NatMap underlying F :=
  asName.seq (Yoneda.inverse (F := F) a)

theorem identity_element (g : NatMap underlying F) :
    Yoneda.evaluation (readOne.seq g) = evaluate g := rfl

/-- Agreement with the actual evaluation program, with arbitrary ambient point arity. -/
theorem execute_evaluation (n : Nat) (g : NatMap underlying F) :
    (ev n .maps).run F.π (pointAt (C := C) 1)
      (args (pointAt (C := C) 1) (Elements.witness F) .maps (encode (readOne.seq g)))
      (encode (readOne.seq g)) = OnNerves.element F (evaluate g) :=
  OnNerves.evaluation n .maps (encode (readOne.seq g)) (readOne.seq g)

theorem read_extend (a : F.obj 1) :
    readOne.seq (extend (F := F) a) = Yoneda.inverse (F := F) a := by
  change (readOne.seq asName).seq (Yoneda.inverse (F := F) a) = _
  rw [representable]
  rfl

theorem execute_inverse (n : Nat) (a : F.obj 1) :
    (yon n .value).run F.π (pointAt (C := C) 1)
      (args (pointAt (C := C) 1) (Elements.witness F) .value (OnNerves.element F a))
      (OnNerves.element F a) = encode (readOne.seq (extend (F := F) a)) := by
  rw [read_extend]
  exact OnNerves.inverse n .value (OnNerves.element F a) a

theorem evaluate_extend (a : F.obj 1) : evaluate (extend (F := F) a) = a := by
  rw [← identity_element, read_extend]
  exact OnNerves.evaluation_inverse a

theorem extend_evaluate (g : NatMap underlying F) : extend (evaluate g) = g := by
  unfold extend
  rw [← identity_element, OnNerves.inverse_evaluation]
  rfl

theorem unique (a : F.obj 1) : ∃ g : NatMap underlying F,
    evaluate g = a ∧ ∀ h : NatMap underlying F, evaluate h = a → h = g :=
  ⟨extend (F := F) a, evaluate_extend a, fun h e =>
    (extend_evaluate h).symm.trans (congrArg (extend (F := F)) e)⟩

theorem determined (g : NatMap underlying F) {n : Nat} (x : V n) :
    g.app n x = F.map (pack (Based.name x)) (evaluate g) :=
  congrArg (fun k => k.app n x) (extend_evaluate g).symm

/-- The inverse on the representable sends the generic point back to evaluation at 1. -/
theorem inverse_one : Yoneda.inverse (F := underlying) (1 : V 1) = readOne :=
  OnNerves.inverse_evaluation readOne

/-- The image of an arbitrary element under a map in Fin_* can also be
computed by evaluating the Yoneda extension at the corresponding composite. -/
theorem lift_is_yoneda {a b : Nat} (f : Based a b) (x : V a) :
    move f x = (Yoneda.inverse (F := underlying) (1 : V 1)).app b
      ((pack (Based.name x)).seq (pack f)) := by
  rw [inverse_one, move_eq, pack_seq]
  rfl

end RSTT.Simplicial.Transfer.FinStar
