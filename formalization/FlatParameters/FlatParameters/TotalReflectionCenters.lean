import FlatParameters.TotalReflectionDecoder

/-! The center induced by the total action agrees with a point on the fiber graph. -/
namespace RSTT.FlatParameters.Derivation.TotalReflection
open TT Script
set_option maxRecDepth 24000
set_option maxHeartbeats 5700000

def project (x a b f z : Script) := asT (decode x a b f z) (arr (line x a b f z) (display a f z))
def lifted (x a b f e j : Script) :=
  lam (app b j) fun y =>
    let z := pair (total x b) j y
    app (project x a b f z) (fst (app e z))
def proof (i : Nat) := lam criterion fun finish =>
  args i lam fun x a b f => lam (premise x a b f) fun e => lam x fun j =>
    let c := lifted x a b f e j
    let h := lam (app a j) fun u =>
      let z := pair (total x a) j u
      let v := app (totalAct x a b f) z
      let p := canonical (total x a) (totalAct x a b f) z
      ap (project x a b f v) (app (snd (app e v)) p)
    app (app (app (app (app finish (app a j)) (app b j)) (app f j)) c) h
def proveType (i : Nat) := arr criterion (goal i)
theorem proofSmall : Every .empty (proof 0).read (proveType 0).read :=
  verified (t:=proof 0) (a:=proveType 0) 100 (by unfold derivable; decide +kernel)
theorem proofLarge : Every .empty (proof 1).read (proveType 1).read :=
  verified (t:=proof 1) (a:=proveType 1) 100 (by unfold derivable; decide +kernel)

end RSTT.FlatParameters.Derivation.TotalReflection
