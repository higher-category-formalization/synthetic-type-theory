import FlatParameters.RhoArranged

/-! Eliminate the two-edge base horn and the displayed horn above it. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT Script Sorting
set_option maxRecDepth 24000
set_option maxHeartbeats 4300000

namespace Outer

def byTriple (a : Script) (b : Script → Script) (p : Script → Script → Script)
    (aim : Script → Script) (body : Script → Script → Script → Script) :=
  let d := fun x => sig (b x) (p x)
  lam (sig a d) fun z => split z (lam (sig a d) aim) (lam a fun x =>
    byPair (b x) (p x) (fun w => aim (pair (sig a d) x w)) (body x))

def tripleData (n k : Nat) (bind : Script → (Script → Script) → Script)
    (body : Script → Script → Script → Script → Script → Script) :=
  bind (U k) fun a => bind (U k) fun b => bind (arr a (arr b (U k))) fun p =>
  let rest := fun x => sig b (bin p x)
  bind (arr (sig a rest) (U n)) fun c =>
  bind (piT a fun x => piT b fun y => piT (bin p x y) fun z =>
    app c (pair (sig a rest) x (pair (rest x) y z))) (body a b p c)
def tripleType (n k : Nat) := tripleData n k piT fun a b p c _ =>
  piT (sig a fun x => sig b (bin p x)) (app c)
def tripleTerm (n k : Nat) := tripleData n k lam fun a b p c h =>
  byTriple a (fun _ => b) (bin p) (app c) fun x y z => app (bin h x y) z
theorem tripleChecked0 : Every .empty (tripleTerm 0 0).read (tripleType 0 0).read :=
  verified (t := tripleTerm 0 0) (a := tripleType 0 0) 85 (by unfold derivable; decide +kernel)
theorem tripleChecked1 : Every .empty (tripleTerm 1 0).read (tripleType 1 0).read :=
  verified (t := tripleTerm 1 0) (a := tripleType 1 0) 85 (by unfold derivable; decide +kernel)
theorem tripleLarge : Every .empty (tripleTerm 1 1).read (tripleType 1 1).read :=
  verified (t := tripleTerm 1 1) (a := tripleType 1 1) 85 (by unfold derivable; decide +kernel)

end Outer
end RSTT.FlatParameters.Derivation.Promotion.Rho
