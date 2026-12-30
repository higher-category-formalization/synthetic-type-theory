import FlatParameters.TotalRetract

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 33000
set_option maxHeartbeats 8900000

namespace TotalContraction
open Script TotalReflection

def four (v x a b f : Script) := app (app (app (app v x) a) b) f
def rep (s k r e : Script) := lam s fun z =>
  back (app k z) r e (TotalReflection.canonical s k z)
def pairBase (x a b f r e j u : Script) :=
  app (rep (total x a) (totalAct x a b f) r e) (pair (total x a) j u)
def graph (n : Nat) (d e : Script) :=
  args n piT fun x a b f =>
    piT x fun j => piT (app a j) (pairBase x a b f (four d x a b f) (four e x a b f) j)
def conclusion (n : Nat) := args n piT fun x a b f =>
  result (total x a) (total x b) (totalAct x a b f) (lam (total x b) (display a f))
def onSums (n : Nat) := args n piT fun x a b f =>
    let s := total x a
    let t := total x b
    let k := totalAct x a b f
    let d := lam t (display a f)
    piT (piT t fun z => arr (line x a b f z) (display a f z)) fun r =>
      piT (piT t fun z => arr (display a f z) (line x a b f z)) fun l =>
        arr (piT s (app (rep s k r l))) (result s t k d)
def introType (n : Nat) := arr (contractType n) (onSums n)
def introduction (n : Nat) := lam (contractType n) fun q => args n lam fun x a b f =>
  four q (total x a) (total x b) (totalAct x a b f) (lam (total x b) (display a f))
theorem introductionChecked0 : Every .empty (introduction 0).read (introType 0).read :=
  verified (t:=introduction 0) (a:=introType 0) 100 (by unfold derivable; decide +kernel)

theorem introductionChecked1 : Every .empty (introduction 1).read (introType 1).read :=
  verified (t:=introduction 1) (a:=introType 1) 100 (by unfold derivable; decide +kernel)


end TotalContraction
end RSTT.FlatParameters.Derivation
