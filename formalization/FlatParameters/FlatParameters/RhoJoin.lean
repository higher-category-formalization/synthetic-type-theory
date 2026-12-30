import FlatParameters.RhoExtract

/-! Recognize pairs up to a path even when η of the base diagram is only propositional. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT Script Sorting
set_option maxRecDepth 24000
set_option maxHeartbeats 4300000

namespace Actual

def imageBody (n : Nat) := lam (transportType n) fun move =>
  lam (atImageType n) fun via => lam (left n) fun l =>
  dataAt n lam fun s x a =>
  let b := displayed s x a
  let u := extract s x a
  let v := join s x a
  let d := arr s x
  let p := lam d fun f => lam s fun t => app a (app f t)
  let compare := app (bin (bin via (diagram s x a) b) u v) (app (bin l s x) a)
  lam b fun z => split z (lam b fun w => path (app u (app v w)) w)
    (lam d fun f => lam (sec s a f) fun h =>
      let w := bin (bin (app (bin move d s) p) (lam s (app f)) f) (eta f) h
      let t := lam s fun i => pair (full x a) (app f i) (app (fst w) i)
      app (bin compare t (pair b f h)) (snd w))
def imageArgs (n : Nat) := arr (transportType n) (arr (atImageType n) (arr (left n) (right n)))

def decomposeBody (n : Nat) := lam (qinvType n) fun inv =>
  lam (left n) fun l => lam (right n) fun r =>
  dataAt n lam fun s x a =>
    let compare := bin (bin inv (diagram s x a) (displayed s x a)) (extract s x a) (join s x a)
    bin compare (app (bin l s x) a) (app (bin r s x) a)
def decomposeArgs (n : Nat) := arr (qinvType n) (arr (left n) (arr (right n) (decompose n)))
theorem imageChecked0 : Every .empty (imageBody 0).read (imageArgs 0).read :=
  verified (t := imageBody 0) (a := imageArgs 0) 130 (by unfold derivable; decide +kernel)
theorem imageChecked1 : Every .empty (imageBody 1).read (imageArgs 1).read :=
  verified (t := imageBody 1) (a := imageArgs 1) 130 (by unfold derivable; decide +kernel)
theorem decomposeChecked0 : Every .empty (decomposeBody 0).read (decomposeArgs 0).read :=
  verified (t := decomposeBody 0) (a := decomposeArgs 0) 95 (by unfold derivable; decide +kernel)
theorem decomposeChecked1 : Every .empty (decomposeBody 1).read (decomposeArgs 1).read :=
  verified (t := decomposeBody 1) (a := decomposeArgs 1) 95 (by unfold derivable; decide +kernel)
def ext (n : Nat) := if n = 0 then extProof.read else GlobalChoice.enlarge
def toLeft (n : Nat) := Expr.two .app (retractBody n).read (ext n)
def toRight (n : Nat) := Expr.two .app
  (evaluate (imageBody n).read (transportBody n).read (shift n (atImage 0).read)) (toLeft n)
def toPair (n : Nat) := Expr.two .app
  (evaluate (decomposeBody n).read (qinvRule n).read (toLeft n)) (toRight n)

theorem leftReady0 (Γ : Env) : Judges Γ (toLeft 0) (left 0).read :=
  (retractChecked0.closed 0 Γ).app (funext.closed 0 Γ)
theorem rightReady0 (Γ : Env) : Judges Γ (toRight 0) (right 0).read :=
  (((imageChecked0.app transportChecked0).closed 0 Γ).app
    (atImageTyped.closed 0 Γ)).app (leftReady0 Γ)
theorem decomposeReady0 (Γ : Env) : Judges Γ (toPair 0) (decompose 0).read :=
  (((decomposeChecked0.closed 0 Γ).app (qinv Γ 0)).app (leftReady0 Γ)).app (rightReady0 Γ)
theorem leftReady1 (Γ : Env) : Judges Γ (toLeft 1) (left 1).read :=
  (retractChecked1.closed 0 Γ).app (GlobalChoice.enlargeTyped Γ)
theorem rightReady1 (Γ : Env) : Judges Γ (toRight 1) (right 1).read :=
  (((imageChecked1.app transportChecked1).closed 0 Γ).app
    (atImageTyped.closed 1 Γ)).app (leftReady1 Γ)
theorem decomposeReady1 (Γ : Env) : Judges Γ (toPair 1) (decompose 1).read :=
  (((decomposeChecked1.closed 0 Γ).app (qinv Γ 1)).app (leftReady1 Γ)).app (rightReady1 Γ)
end Actual
end RSTT.FlatParameters.Derivation.Promotion.Rho
