import FlatParameters.TotalCriterion

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 33000
set_option maxHeartbeats 8900000

namespace PowerTransfer
open Script
open SmallPower (apply5 call)

def raised (t a f : Script) := lam (arr t a) fun g => lam t fun i => app f (app g i)
def invType (n : Nat) := piT (U 0) fun t =>
  piT (U n) fun a => piT (U n) fun b => piT (arr a b) fun f =>
    arr (eqv a b f) (eqv (arr t a) (arr t b) (raised t a f))
def liftInv (n : Nat) := lam (extTypeAt 0 n) fun fe => lam (qinvType n) fun q =>
  lam (U 0) fun t => lam (U n) fun a => lam (U n) fun b => lam (arr a b) fun f =>
  lam (eqv a b f) fun e =>
    let g := lam b (select e)
    let l := lam (arr t a) fun h => apply5 fe t (lam t fun _ => a)
      (lam t fun i => app g (app f (app h i))) h
      (lam t fun i => selectedLeft a f e (app h i))
    let r := lam (arr t b) fun h => apply5 fe t (lam t fun _ => b)
      (lam t fun i => app f (app g (app h i))) h (lam t fun i => snd (fst (app e (app h i))))
    app (apply5 q (arr t a) (arr t b) (raised t a f) (raised t b g) l) r
def invArgs (n : Nat) := arr (extTypeAt 0 n) (arr (qinvType n) (invType n))
theorem liftInvChecked0 : Every .empty (liftInv 0).read (invArgs 0).read :=
  verified (t:=liftInv 0) (a:=invArgs 0) 100 (by unfold derivable; decide +kernel)

theorem liftInvChecked1 : Every .empty (liftInv 1).read (invArgs 1).read :=
  verified (t:=liftInv 1) (a:=invArgs 1) 100 (by unfold derivable; decide +kernel)



def liftRule (n : Nat) := evaluate (liftInv n).read
  (if n = 0 then shift 0 extProof.read else GlobalChoice.enlarge) (qinvRule n).read
theorem liftRuleTyped (Γ : Env) (n : Nat) (hn : n ≤ 1) :
    Judges Γ (liftRule n) (invType n).read := by
  have h : n = 0 ∨ n = 1 := by omega
  rcases h with rfl | rfl
  · exact ((liftInvChecked0.closed 0 Γ).app (functionExtensionality Γ 0)).app (qinv Γ 0)
  · exact ((liftInvChecked1.closed 0 Γ).app (GlobalChoice.enlargeTyped Γ)).app (qinv Γ 1)

end PowerTransfer
end RSTT.FlatParameters.Derivation
