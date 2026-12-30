import FlatParameters.RhoCurry

/-! Composition and totalization of equivalences, with small displayed types over a possibly large base. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT Script Sorting
set_option maxRecDepth 24000
set_option maxHeartbeats 4300000

namespace Actual

def composite (a f g : Script) := lam a fun x => app g (app f x)
def series (n : Nat) (bind : Script → (Script → Script) → Script)
    (body : Script → Script → Script → Script → Script → Script → Script → Script) :=
  bind (U n) fun a => bind (U n) fun b => bind (U n) fun c =>
  bind (arr a b) fun f => bind (arr b c) fun g =>
  bind (eqv a b f) fun h => bind (eqv b c g) (body a b c f g h)

def chain (n : Nat) := series n piT fun a _ c f g _ _ => eqv a c (composite a f g)
def chainBody (n : Nat) := lam (qinvType n) fun inv =>
  series n lam fun a b c f g h k =>
  let u := lam b (Derivation.select h)
  let v := lam c (Derivation.select k)
  let l := lam a fun x =>
    joinPath n a (app u (app v (app g (app f x)))) (app u (app f x)) x
      (ap u (selectedLeft b g k (app f x))) (selectedLeft a f h x)
  let r := lam c fun y =>
    joinPath n c (app g (app f (app u (app v y)))) (app g (app v y)) y
      (ap g (snd (fst (app h (app v y))))) (snd (fst (app k y)))
  bin (bin (bin inv a c) (composite a f g) (composite c v u)) l r
def chainArgs (n : Nat) := arr (qinvType n) (chain n)
theorem chainChecked : Every .empty (chainBody 0).read (chainArgs 0).read :=
  verified (t := chainBody 0) (a := chainArgs 0) 95 (by unfold derivable; decide +kernel)

def composeEquiv (n : Nat) := Expr.two .app (shift n (chainBody 0).read) (qinvRule n).read
theorem composeTyped0 (Γ : Env) : Judges Γ (composeEquiv 0) (chain 0).read :=
  (chainChecked.closed 0 Γ).app (qinv Γ 0)
theorem composeTyped1 (Γ : Env) : Judges Γ (composeEquiv 1) (chain 1).read :=
  (chainChecked.closed 1 Γ).app (qinv Γ 1)

def alongAll (n : Nat) := params n piT fun a p q k => arr (eachEquiv a p q k)
  (eqv (full a p) (full a q) (totalAct a p q k))
def totalBody (n : Nat) := lam (liftType n) fun j =>
  params n lam fun a p q k => lam (eachEquiv a p q k) fun h =>
  lam (full a q) fun z => app (act j a p q k z) (bin h (fst z) (snd z))
def totalArgs (n : Nat) := arr (liftType n) (alongAll n)
theorem totalChecked0 : Every .empty (totalBody 0).read (totalArgs 0).read :=
  verified (t := totalBody 0) (a := totalArgs 0) 95 (by unfold derivable; decide +kernel)
theorem totalChecked1 : Every .empty (totalBody 1).read (totalArgs 1).read :=
  verified (t := totalBody 1) (a := totalArgs 1) 95 (by unfold derivable; decide +kernel)
def totalize (n : Nat) := app (totalBody n) (totalFiber n)
theorem totalize0 : Every .empty (totalize 0).read (alongAll 0).read :=
  totalChecked0.app totalReady0
theorem totalize1 : Every .empty (totalize 1).read (alongAll 1).read :=
  totalChecked1.app totalReady1

end Actual
end RSTT.FlatParameters.Derivation.Promotion.Rho
