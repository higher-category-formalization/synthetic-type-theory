import FlatParameters.TotalReflectionFlat

/-! Apply reflection at small and large bases and spell out the
restriction at the underlying point of a flat parameter. -/
namespace RSTT.FlatParameters.Derivation.TotalReflectionClient
open TT TT.Form

def goal (x : Form) (j : Form) (p : Form → Form) :=
  all (arr x (U 0)) fun a => all (arr x (U 0)) fun b =>
  all (all x fun i => arr (app a i) (app b i)) fun f =>
    let s := Form.sum x (app a)
    let t := Form.sum x (app b)
    let u := lam s fun z => pair t (fst z) (app (app f (fst z)) (snd z))
    arr (isEquiv s t u) (all j fun y => isEquiv (app a (p y)) (app b (p y)) (app f (p y)))

example (Γ : Env) : Judges Γ (TotalReflection.op 0)
    (all (U 0) (fun x => goal x x id) 0) := TotalReflection.smallTyped Γ
example (Γ : Env) : Judges Γ (TotalReflection.op 1)
    (all (U 1) (fun x => goal x x id) 0) := TotalReflection.largeTyped Γ

example (Γ : Env) : Judges Γ (TotalReflection.flatOp 0 (I 0))
    (goal I (flat I) (unary .out) 0) :=
  TotalReflection.flatSmall (.basic .interval)
example (Γ : Env) : Judges Γ (TotalReflection.flatOp 1 (.univ 0))
    (goal (U 0) (flat (U 0)) (unary .out) 0) :=
  TotalReflection.flatLarge (.typeU 0)
end RSTT.FlatParameters.Derivation.TotalReflectionClient
