import FlatParameters.RhoReorderRight

/-! Assemble the two inverse composites into the equivalence for regrouped sections. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT Script Sorting
set_option maxRecDepth 24000
set_option maxHeartbeats 4300000

namespace Outer

def grouped (n : Nat) := withPoint n piT fun i b x a =>
  eqv (arranged i b x a) (displayedHorn i b x a) (gather i b x a)
def regroup (n : Nat) := lam (reorderL n) fun l => lam (reorderR n) fun r =>
  lam (qinvType n) fun inv =>
  withPoint n lam fun i b x a =>
    let f := gather i b x a
    let g := release i b x a
    bin (bin (bin inv (arranged i b x a) (displayedHorn i b x a)) f g)
      (bin (bin l i b) x a) (bin (bin r i b) x a)
def regroupArgs (n : Nat) := arr (reorderL n) (arr (reorderR n) (arr (qinvType n) (grouped n)))
theorem regroupChecked0 : Every .empty (regroup 0).read (regroupArgs 0).read :=
  verified (t := regroup 0) (a := regroupArgs 0) 95 (by unfold derivable; decide +kernel)
theorem regroupChecked1 : Every .empty (regroup 1).read (regroupArgs 1).read :=
  verified (t := regroup 1) (a := regroupArgs 1) 95 (by unfold derivable; decide +kernel)
def onLeft (n : Nat) := app (reorderLAct n) (arrangedProof n)
def onRight (n : Nat) := app (reorderRAct n) (groupedProof n)
def inverses (n : Nat) := bin (regroup n) (onLeft n) (onRight n)
def regroupProof (n : Nat) := Expr.two .app (inverses n).read (qinvRule n).read
theorem regroupTyped0 (Γ : Env) : Judges Γ (regroupProof 0) (grouped 0).read := by
  have l : Every .empty (onLeft 0).read (reorderL 0).read :=
    reorderLChecked0.app arrangedReady0
  have r : Every .empty (onRight 0).read (reorderR 0).read :=
    reorderRChecked0.app groupedReady0
  have h : Every .empty (inverses 0).read (arr (qinvType 0) (grouped 0)).read :=
    (regroupChecked0.app l).app r
  exact (h.closed 0 Γ).applyFn (qinv Γ 0)
theorem regroupTyped1 (Γ : Env) : Judges Γ (regroupProof 1) (grouped 1).read := by
  have l : Every .empty (onLeft 1).read (reorderL 1).read :=
    reorderLChecked1.app arrangedReady1
  have r : Every .empty (onRight 1).read (reorderR 1).read :=
    reorderRChecked1.app groupedReady1
  have h : Every .empty (inverses 1).read (arr (qinvType 1) (grouped 1)).read :=
    (regroupChecked1.app l).app r
  exact (h.closed 0 Γ).applyFn (qinv Γ 1)
end Outer
end RSTT.FlatParameters.Derivation.Promotion.Rho
