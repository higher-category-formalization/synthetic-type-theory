import FlatParameters.LimitParams

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Limits
open Script Sorting
def relativeBody (n : Nat) := lam (pathType n) fun h => lam (specializeType n) fun k =>
  withDiagram n lam fun a b j t e x u =>
    let p := lift h a b j t e
    lam (arr b t) fun f =>
      let op := app (bin (lift k a b j t e) x u) f
      app op (lam x fun w => bin p f (lam b fun _ => app u w))

def relativeInputs (n : Nat) := arr (pathType n) (arr (specializeType n) (relativeType n))

theorem relativeBodyTyped : Every .empty (relativeBody 0).read (relativeInputs 0).read :=
  verified (t := relativeBody 0) (a := relativeInputs 0) 80 (by unfold derivable; decide +kernel)

def specializeOp := Expr.two .app (shift 0 (specialize 0).read) combine
theorem specializeTyped (Γ : Env) : Judges Γ specializeOp (specializeType 0).read := by
  have h : Judges Γ (shift 0 (specialize 0).read) ((prodType 0).read.fn (specializeType 0).read) :=
    specTyped.closed 0 Γ
  exact h.applyFn (combineTyped Γ)

def pathFamily := evaluate (shift 0 (relativeBody 0).read) onPaths specializeOp

theorem pathFamilyTyped (Γ : Env) : Judges Γ pathFamily (relativeType 0).read := by
  have h : Judges Γ (shift 0 (relativeBody 0).read)
      ((pathType 0).read.fn ((specializeType 0).read.fn (relativeType 0).read)) :=
    relativeBodyTyped.closed 0 Γ
  exact (h.applyFn (pathsTyped Γ)).applyFn (specializeTyped Γ)
end Limits
end RSTT.FlatParameters.Derivation
