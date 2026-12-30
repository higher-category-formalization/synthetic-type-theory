import FlatParameters.GlobalData

/-! A comparison of complete selections. The local-to-global implication may depend on an entire local selection. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 30000
set_option maxHeartbeats 7400000

namespace GlobalChoice
open Script Sorting
open SmallPower (apply5 thick)

def aim := base piT fun b s a k p q =>
  arr (mere b s p) (arr (mere b s q)
    (arr (descent b s a k p q) (arr (consequence b s q p)
      (equiv (choices b s a k p) (choices b s a k q)))))
def assemble := lam (qinvType 1) fun qi => lam (invariantType 0) fun l =>
  lam (invariantType 1) fun r =>
  base lam fun b s a k p q =>
  lam (mere b s p) fun hp => lam (mere b s q) fun hq =>
  lam (descent b s a k p q) fun f => lam (consequence b s q p) fun g =>
    let t := choices b s a k p
    let v := choices b s a k q
    let up := forward b s a k p q f
    let dn := backward b s a k p q g
    let loop := fun h m n => lam b fun u => lam (app s u) fun z =>
      lam (bin h u z) fun c => app (bin n u z) (app (bin m u z) c)
    let L := lam t fun w =>
      bin (bin (bin (bin l b s) a k) p hp) (loop p (app f w) g) w
    let R := lam v fun w =>
      bin (bin (bin (bin r b s) a k) q hq) (loop q g (app f (app dn w))) w
    pair (equiv t v) up (bin (bin (bin qi t v) up dn) L R)
def inputs := arr (qinvType 1) (arr (invariantType 0) (arr (invariantType 1) aim))
theorem assembleChecked : Every .empty assemble.read inputs.read :=
  verified (t:=assemble) (a:=inputs) 80 (by unfold derivable; decide +kernel)
def comparison := evaluate (.two .app assemble.read (qinvRule 1).read) small large
theorem comparisonTyped (Γ : Env) : Judges Γ comparison aim.read :=
  (((assembleChecked.closed 0 Γ).app (qinv Γ 1)).app (smallTyped Γ)).app (largeTyped Γ)

end GlobalChoice
end RSTT.FlatParameters.Derivation
