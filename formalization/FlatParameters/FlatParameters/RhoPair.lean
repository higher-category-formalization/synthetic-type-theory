import FlatParameters.RhoNormal

/-! Identify insertion at a reflexive pair, keeping the target equality. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT Script Sorting
set_option maxRecDepth 24000
set_option maxHeartbeats 4300000

theorem normalBeta (n : Nat) : Conv (sameType n).read (normalAt n).read := by
  iterate 6 apply Conv.bind (.refl _)
  refine Conv.two (.symm ?_) (.refl _)
  apply Conv.trans (Conv.two (Conv.two (Conv.two (Conv.two (Conv.two .beta (.refl _)) (.refl _)) (.refl _)) (.refl _)) (.refl _))
  apply Conv.trans (Conv.two (Conv.two (Conv.two (Conv.two .beta (.refl _)) (.refl _)) (.refl _)) (.refl _))
  apply Conv.trans (Conv.two (Conv.two (Conv.two .beta (.refl _)) (.refl _)) (.refl _))
  apply Conv.trans (Conv.two (Conv.two .beta (.refl _)) (.refl _))
  apply Conv.trans (Conv.two .beta (.refl _))
  apply Conv.trans (.two (.two .beta (.refl _)) (.refl _))
  apply Conv.trans (.two .split (.refl _))
  apply Conv.trans (Conv.two (Conv.two .beta (.refl _)) (.refl _))
  apply Conv.trans (Conv.two .beta (.refl _))
  apply Conv.trans .beta
  refine Conv.pack ?_ (.pack (.refl _) .fst .fst) ?_
  · exact .bind (.refl _) (.two (.refl _) (.symm .beta))
  · apply Conv.trans (.two (.refl _) .snd)
    apply Conv.trans .apRefl
    exact .one (.trans .beta (.trans (.pack (.refl _) (.refl _) (.trans (.one .beta) .snd)) (.symm .beta)))

theorem ready0 : Every .empty (same 0).read (normalAt 0).read :=
  normalChecked0.conv normalTyped0 (normalBeta 0)
theorem ready1 : Every .empty (same 1).read (normalAt 1).read :=
  normalChecked1.conv normalTyped1 (normalBeta 1)

def base (n : Nat) := bin (baseStep n) (insert n) (same n)
theorem baseReady0 : Every .empty (base 0).read (baseType 0 (insert 0)).read :=
  (baseChecked0.app insertChecked0).app ready0
theorem baseReady1 : Every .empty (base 1).read (baseType 1 (insert 1)).read :=
  (baseChecked1.app insertChecked1).app ready1

end RSTT.FlatParameters.Derivation.Promotion.Rho
