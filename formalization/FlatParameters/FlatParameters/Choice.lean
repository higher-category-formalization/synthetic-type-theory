import FlatParameters.Reassemble
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

open Script

def choiceType (i : Nat) := families i fun a p q =>
  eqv (combine a p q) (collect a p q) (gather a p q)
def choiceBody (i : Nat) := lam (leftType i) fun l => lam (rightType i) fun r =>
  lam (qinvType i) fun convert =>
  lam (U i) fun a => lam (arr a (U i)) fun p => lam (familyType i a p) fun q =>
  let f := gather a p q
  let g := assemble a p q
  let k := app (app (app (app convert (combine a p q)) (collect a p q)) f) g
  app (app k (app (app (app l a) p) q)) (app (app (app r a) p) q)
def withQuasi (i : Nat) := arr (qinvType i) (choiceType i)
def choiceInputs (i : Nat) := arr (leftType i) (arr (rightType i) (withQuasi i))

theorem choiceBodyTyped :
    Every .empty (choiceBody 0).read (choiceInputs 0).read :=
  verified (t := choiceBody 0) (a := choiceInputs 0) 80 (by unfold derivable; decide +kernel)

def beforeChoice := app (app (choiceBody 0) leftProof) rightProof

theorem beforeChoiceTyped : Every .empty beforeChoice.read (withQuasi 0).read :=
  (choiceBodyTyped.app leftTyped).app rightTyped

def choiceProof (i : Nat) := Expr.two .app (shift i beforeChoice.read) (qinvRule i).read

theorem choiceTyped (Γ : Env) (i : Nat) : Judges Γ (choiceProof i) (choiceType i).read := by
  have t : Judges Γ (shift i beforeChoice.read) ((qinvType i).read.fn (choiceType i).read) :=
    beforeChoiceTyped.closed i Γ
  exact t.applyFn (qinv Γ i)

end RSTT.FlatParameters.Derivation
