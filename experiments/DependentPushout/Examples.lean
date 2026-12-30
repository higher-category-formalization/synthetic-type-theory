import FlatParameters.PushOperation
import FlatParameters.OtherElimination

open RSTT RSTT.TT RSTT.FlatParameters
open RSTT.FlatParameters.Derivation
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
variable (Γ : Env) (i : Nat)

example : Judges Γ (basicType (.pushElim i) 0) (.univ (i+1)) := pushoutTyped Γ i
example : Judges Γ (basicType (.truncElim i) 0) (.univ (i+1)) := truncationTyped Γ i
example : Judges Γ (basicType (.sumElim i) 0) (.univ (i+1)) := coproductTyped Γ i

example : Judges Γ (Push.apply i Push.induced) (Push.result i 0) := Push.inducedTyped Γ i
example : Judges Γ (Push.apply i Push.computes) (Push.beta i 0) := Push.computesTyped Γ i
example : Judges Γ (Push.apply i Push.unique) (Push.contraction i 0) := Push.uniqueTyped Γ i

example : Judges Γ (.two .app (shift i (Other.sumTerm 0 0)) (.basic (.sumElim i)))
    (Other.sumBody i) := Other.sumOperation Γ i

example : Judges Γ (.two .app (shift i (Other.truncTerm 0 0)) (.basic (.truncElim i)))
    (Other.truncBody i) := Other.truncOperation Γ i

example : (Basic.pushElim i).early = false := rfl
example : (Basic.truncElim i).early = false := rfl
example : (Basic.sumElim i).early = false := rfl

#print axioms RSTT.FlatParameters.Derivation.Push.computesTyped
#print axioms RSTT.FlatParameters.Derivation.Push.uniqueTyped
