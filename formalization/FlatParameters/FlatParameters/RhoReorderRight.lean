import FlatParameters.RhoReorderLeft

/-! The inverse composite on displayed horns, checked by the grouped eliminator. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT Script Sorting
set_option maxRecDepth 24000
set_option maxHeartbeats 4300000

namespace Outer

def reorderR (n : Nat) := withPoint n piT fun i b x a =>
  triangles (displayedHorn i b x a) (gather i b x a) (release i b x a)
def reorderRAct (n : Nat) := lam (groupedType n) fun recursor =>
  withPoint n lam fun i b x a =>
    let r := displayedHorn i b x a
    let f := release i b x a
    let g := gather i b x a
    let pred := lam r fun z => path (app g (app f z)) z
    let atData := lam (arr i x) fun u => lam (line i a u) fun s =>
      lam (arr i x) fun v => lam (line i a v) fun w =>
      lam (path (app u b) (app v b)) fun p =>
      lam (codeAtPoint x a (app u b) (app v b) p (app s b) (app w b)) fun e =>
        refl (group i b x a u s v w p e)
    bin (bin (bin recursor i b) x a) pred atData
def reorderRArgs (n : Nat) := arr (groupedType n) (reorderR n)
theorem reorderRChecked0 : Every .empty (reorderRAct 0).read (reorderRArgs 0).read :=
  verified (t := reorderRAct 0) (a := reorderRArgs 0) 95 (by unfold derivable; decide +kernel)
theorem reorderRChecked1 : Every .empty (reorderRAct 1).read (reorderRArgs 1).read :=
  verified (t := reorderRAct 1) (a := reorderRArgs 1) 95 (by unfold derivable; decide +kernel)
end Outer
end RSTT.FlatParameters.Derivation.Promotion.Rho
