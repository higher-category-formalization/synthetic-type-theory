import FlatParameters.GlobalExt
import FlatParameters.Glue36Lines

/-! Every line in the product is a pair of lines up to a specified path. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT Script
namespace Lines
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

def base (x i : Script) := sig x fun _ => i
def combine (x i v k : Script) := lam i fun j => pair (base x i) (app v j) (app k j)
def onPairs (x i d : Script) := piT (arr i x) fun v => piT (arr i i) fun k =>
  app d (combine x i v k)
def condition (n : Nat) := piT (U 0) fun i => piT (U n) fun x =>
  piT (arr (arr i (base x i)) (U 0)) fun d => arr (onPairs x i d)
    (piT (arr i (base x i)) (app d))
def proof (n : Nat) := lam (extTypeAt 0 n) fun ext => lam (U 0) fun i => lam (U n) fun x =>
  let b := base x i
  let lines := arr i b
  lam (arr lines (U 0)) fun d => lam (onPairs x i d) fun h => lam lines fun t =>
    let v := lam i fun j => fst (app t j)
    let k := lam i fun j => snd (app t j)
    let f := combine x i v k
    let point := lam b fun z => Script.path (pair b (fst z) (snd z)) z
    let sec := lam x fun y => lam i fun j => refl (pair b y j)
    let p := lam i fun j => split (app t j) point sec
    let r := app (app (app (app (app ext i) (lam i fun _ => b)) f) t) p
    elim 0 lines f (lam lines fun w => lam (Script.path f w) fun _ => app d w)
      (app (app h v) k) t r
def args (n : Nat) := arr (extTypeAt 0 n) (condition n)
theorem small : Every .empty (proof 0).read (args 0).read :=
  verified (t:=proof 0) (a:=args 0) 125 (by unfold derivable; decide +kernel)
theorem large : Every .empty (proof 1).read (args 1).read :=
  verified (t:=proof 1) (a:=args 1) 125 (by unfold derivable; decide +kernel)

def operator (n : Nat) := Expr.two .app (proof n).read
  (if n = 0 then extProof.read else GlobalChoice.enlarge)

theorem operatorTyped (Γ : Env) (n : Nat) (h : n = 0 ∨ n = 1) :
    Judges Γ (operator n) (condition n).read := by
  rcases h with rfl|rfl
  · exact (small.closed 0 Γ).app (functionExtensionality Γ 0)
  · exact (large.closed 0 Γ).app (GlobalChoice.enlargeTyped Γ)

end Lines

end RSTT.FlatParameters.Derivation.Glue36
