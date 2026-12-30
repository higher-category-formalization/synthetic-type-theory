import FlatParameters.TotalReflectionFlat

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 33000
set_option maxHeartbeats 8900000

namespace TotalContraction
open Script TotalReflection

def encode (x a b f z : Script) :=
  let s := total x a
  let t := total x b
  let m := lam t fun w => arr (display a f w) (line x a b f w)
  let step := lam x fun j => lam (app b j) fun y =>
    lam (fiberT (app a j) (app f j) y) fun v =>
      pair (line x a b f (pair t j y)) (pair s j (fst v))
        (ap (lam (app b j) (pair t j)) (snd v))
  asT (split z m step) (arr (display a f z) (line x a b f z))
def encodeType (i : Nat) := args i piT fun x a b f => piT (total x b) fun z =>
  arr (display a f z) (line x a b f z)
def encoder (i : Nat) := args i lam fun x a b f => lam (total x b) (encode x a b f)

def round (x a b f z u : Script) :=
  path (app (encode x a b f z) (app (TotalReflection.project x a b f z) u)) u
def atSource (x a b f v : Script) :=
  round x a b f (app (totalAct x a b f) v) (TotalReflection.canonical (total x a) (totalAct x a b f) v)
def startType (i : Nat) := args i piT fun x a b f => piT x fun j =>
  piT (app a j) fun u => atSource x a b f (pair (total x a) j u)
def start (i : Nat) := args i lam fun x a b f =>
  let s := total x a
  lam x fun j => lam (app a j) fun u =>
    asT (refl (TotalReflection.canonical s (totalAct x a b f) (pair s j u)))
      (atSource x a b f (pair s j u))

theorem encoderChecked0 : Every .empty (encoder 0).read (encodeType 0).read :=
  verified (t:=encoder 0) (a:=encodeType 0) 100 (by unfold derivable; decide +kernel)

theorem encoderChecked1 : Every .empty (encoder 1).read (encodeType 1).read :=
  verified (t:=encoder 1) (a:=encodeType 1) 100 (by unfold derivable; decide +kernel)

theorem startChecked0 : Every .empty (start 0).read (startType 0).read :=
  verified (t:=start 0) (a:=startType 0) 100 (by unfold derivable; decide +kernel)

theorem startChecked1 : Every .empty (start 1).read (startType 1).read :=
  verified (t:=start 1) (a:=startType 1) 100 (by unfold derivable; decide +kernel)



end TotalContraction
end RSTT.FlatParameters.Derivation
