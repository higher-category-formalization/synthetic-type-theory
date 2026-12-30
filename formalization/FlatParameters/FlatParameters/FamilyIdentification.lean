import FlatParameters.TotalCriterion
import FlatParameters.DistributeTypes

namespace RSTT.FlatParameters.Derivation.FamilyPaths
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (familyMap graph arrow specialize)
open TotalReflection (atPoint invertibleTotal)
set_option maxRecDepth 36000
set_option maxHeartbeats 8200000


def extensional (n : Nat) := all (U n) fun a => all (arr a (U 1)) fun d =>
  let t := all a (app d)
  all t fun f => all t fun g => arr (Relative.links a f g) (eq f g)
def rule (n : Nat) := RelativeGluing.graph n all fun x a b f =>
  arr (invertibleTotal x a b f) (eq a b)
def identifyType (n : Nat) := arr (extensional n) (arr (TotalReflection.rule n) (rule n))
def identify (n : Nat) := lam (extensional n) fun ext => lam (TotalReflection.rule n) fun r =>
  RelativeGluing.graph n lam fun x a b f => lam (invertibleTotal x a b f) fun e =>
    five ext x (lam x fun _ => U 0) a b (lam x fun z =>
      four Distribute.asType (app a z) (app b z) (app f z) (six r x a b f e z))

theorem identifyTyped0 : Every .empty (identify 0 0) (identifyType 0 0) :=
  validate (by unfold accepts; decide +kernel)

theorem identifyTyped1 : Every .empty (identify 1 0) (identifyType 1 0) :=
  validate (by unfold accepts; decide +kernel)



def ext (n : Nat) := if n = 0 then GlobalChoice.enlarge else shift 1 extProof.read
def term (n : Nat) := evaluate (identify n 0) (ext n) (TotalReflection.op n)
theorem extTyped (Γ : Env) (n : Nat) (hn : n ≤ 1) : Judges Γ (ext n) (extensional n 0) := by
  have h : n = 0 ∨ n = 1 := by omega
  rcases h with rfl|rfl
  · exact GlobalChoice.enlargeTyped Γ
  · exact functionExtensionality Γ 1
theorem typed (Γ : Env) (n : Nat) (hn : n ≤ 1) : Judges Γ (term n) (rule n 0) := by
  have h : n = 0 ∨ n = 1 := by omega
  rcases h with rfl|rfl
  · exact ((RelativeGluing.specialize identifyTyped0 Γ).app (extTyped Γ _ hn)).app
      (TotalReflection.smallTyped Γ)
  · exact ((RelativeGluing.specialize identifyTyped1 Γ).app (extTyped Γ _ hn)).app
      (TotalReflection.largeTyped Γ)

end RSTT.FlatParameters.Derivation.FamilyPaths
