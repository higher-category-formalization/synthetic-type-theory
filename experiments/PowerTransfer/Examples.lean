import FlatParameters.PowerTransfer
import Lean.Elab.Command

/-! Check proof and type dependencies across namespaces. -/
namespace RecoveryAudit
open Lean RSTT RSTT.FlatParameters

def dependencies (c : ConstantInfo) : Array Name :=
  let extra := match c with
    | .thmInfo v => v.value.getUsedConstants
    | .defnInfo v => v.value.getUsedConstants
    | .opaqueInfo v => v.value.getUsedConstants
    | .inductInfo v => v.ctors.toArray
    | _ => #[]
  c.type.getUsedConstants ++ extra

def excluded : List Name := [`HigherToposTheory, `Straightening, `RSTT.Grothendieck,
  `RSTT.CategoryUniverse, `RSTT.ModalSTT, `RSTT.Triangulated, `RSTT.HornLifts]

set_option maxHeartbeats 0 in
run_meta do
  let env := (← getEnv).checked.get
  for root in [``Derivation.PowerTransfer.allDims] do
    let mut seen : Std.HashSet Name := {root}
    let mut queue := #[root]
    let mut i := 0
    while h : i < queue.size do
      let k := queue[i]
      i := i+1
      if excluded.any (·.isPrefixOf k) then throwError "unexpected dependency of {root} on {k}"
      let some ci := env.find? k | throwError "unknown declaration {k}"
      for d in dependencies ci do
        if seen.contains d then continue
        seen := seen.insert d
        queue := queue.push d
    if seen.contains ``TT.cat || seen.contains ``TT.catTest || seen.contains ``TT.spaces then
      throwError "unexpected dependence on raw category codes in {root}"
    for d in [``Derivation.PowerTransfer.power,
        ``Derivation.PowerTransfer.Strict.powered,
        ``Derivation.PowerTransfer.Strict.witness,
        ``Derivation.TotalContraction.moveTyped,
        ``Derivation.GlobalChoice.enlargeTyped,
        ``FiberComparison.comparisonTyped, ``FlatPi.appTyped, ``FlatPi.lamTyped] do
      unless seen.contains d do throwError "missing {d} in {root}"
    logInfo m!"{root}    {i} declarations, raw Cat = {seen.contains ``TT.cat}, test = {seen.contains ``TT.catTest}"

end RecoveryAudit

open RSTT RSTT.TT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open RSTT.FlatParameters.Derivation.PowerTransfer
set_option maxRecDepth 42000
set_option maxHeartbeats 15000000

#print axioms PowerTransfer.allDims
#print axioms PowerTransfer.criterion

example {Γ : Env} {n : Nat} {a b c d f h v w p q : Expr}
    (hn : n ≤ 1) (detect : TotalContraction.Detects n)
    (sep : Detection.SeparatesAt n (fun Δ z => ∃ k, Judges Δ k z))
    (s : Strict f h v w)
    (ha : Judges (Γ.lock .flat) a (.univ n)) (hb : Judges (Γ.lock .flat) b (.univ n))
    (hc : Judges (Γ.lock .flat) c (.univ n)) (hd : Judges (Γ.lock .flat) d (.univ n))
    (hf : Judges (Γ.lock .flat) f (a.fn b)) (hh : Judges (Γ.lock .flat) h (c.fn d))
    (hv : Judges (Γ.lock .flat) v (a.fn c)) (hw : Judges (Γ.lock .flat) w (b.fn d))
    (hp : Judges Γ p (FlatParameters.invertible a c v)) (hq : Judges Γ q (FlatParameters.invertible b d w))
    (ht : ∀ m, ∃ k, Judges Γ k (strong m c d h)) :
    ∃ k, Judges Γ k (FlatParameters.invertible a b f) := by
  apply PowerTransfer.criterion hn detect sep ha hb hf
  intro m
  obtain ⟨_,j⟩ := ht m
  exact allDims m hn s ha hb hc hd hf hh hv hw hp hq j
