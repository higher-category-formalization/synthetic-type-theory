import FlatParameters.ConstantUse

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Constant
open Script Sorting Compose

def actualType (n : Nat) := preludeAt n piT fun a m Z b l d k e h c j s =>
  piT (action a m Z b l d k s) fun r => arr (test a m Z b l d e h c j)
    (arr (required n a m Z b l d k e h s r)
    (arr (matching n a m Z b l d k e s r) (arr (select a m Z b l d k (lam a (app s))) (stationary a s))))

def actualArrow := arrow 0 (free 0) (free 1) (free 2) (free 3) (free 4) (free 5) (free 6) (free 11)
def expansion := lam (free 0) (app (free 11))

theorem beta : Conv (actualArrow 16).raw (expansion 16).raw :=
  ((conversion _ _ 40).get (by decide +kernel)).down
theorem change : Conv (useType 0).read (actualType 0).read := by
  have h := convSub (s:=replaceAt 0 (actualArrow 16).raw)
    (t:=replaceAt 0 (expansion 16).raw)
    (by
      intro i
      cases i with
      | zero => exact beta
      | succ i => exact .refl _)
    (arr (select (free 0) (free 1) (free 2) (free 3) (free 4) (free 5) (free 6) (free 16))
      (stationary (free 0) (free 16)) 17).raw
  iterate 16 apply Conv.bind (Conv.refl _)
  refine h.trans (.bind (.refl _) ?_)
  exact .bind (.refl _) (.bind (.refl _) (.two .beta .beta))

theorem actualSort : Every .empty (actualType 0).read (.univ 1) :=
  verified (t:=actualType 0) (a:=U 1) 80 (by unfold derivable; decide +kernel)

theorem actualTyped : Every .empty constancy.read (actualType 0).read :=
  constancyTyped.conv actualSort change

end Constant
end RSTT.FlatParameters.Derivation
