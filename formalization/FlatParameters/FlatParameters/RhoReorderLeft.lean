import FlatParameters.RhoGrouped

/-! The inverse composite on pairs of edge sections, checked on the six generating arguments. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT Script Sorting
set_option maxRecDepth 24000
set_option maxHeartbeats 4300000

namespace Outer

def reorderL (n : Nat) := withPoint n piT fun i b x a =>
  triangles (arranged i b x a) (release i b x a) (gather i b x a)
def reorderLAct (n : Nat) := lam (arrangedType n) fun recursor =>
  withPoint n lam fun i b x a =>
    let r := arranged i b x a
    let f := gather i b x a
    let g := release i b x a
    let pred := lam r fun z => path (app g (app f z)) z
    let atData := lam (arr i x) fun u => lam (line i a u) fun s =>
      lam (arr i x) fun v => lam (line i a v) fun w =>
      lam (path (app u b) (app v b)) fun p =>
      lam (codeAtPoint x a (app u b) (app v b) p (app s b) (app w b)) fun e =>
        refl (ungroup i b x a u s v w p e)
    bin (bin (bin recursor i b) x a) pred atData
def reorderLArgs (n : Nat) := arr (arrangedType n) (reorderL n)
theorem reorderLChecked0 : Every .empty (reorderLAct 0).read (reorderLArgs 0).read :=
  verified (t := reorderLAct 0) (a := reorderLArgs 0) 95 (by unfold derivable; decide +kernel)
theorem reorderLChecked1 : Every .empty (reorderLAct 1).read (reorderLArgs 1).read :=
  verified (t := reorderLAct 1) (a := reorderLArgs 1) 95 (by unfold derivable; decide +kernel)
end Outer
end RSTT.FlatParameters.Derivation.Promotion.Rho
