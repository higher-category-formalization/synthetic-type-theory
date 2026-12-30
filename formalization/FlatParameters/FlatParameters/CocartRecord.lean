import FlatParameters.TotalMap
import FlatParameters.TrianglePath
import FlatParameters.Zip

/-! Transport a final component by equivalences depending on the two preceding witnesses. Both earlier components are projected unchanged. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 30000
set_option maxHeartbeats 7400000

namespace CocartRecord
open Script Sorting


def preserve (law a p q e : Script) :=
  let s := lam a fun _ => p
  let t := lam a fun _ => q
  let f := lam a fun x => fst (app e x)
  let h := lam a fun x => snd (app e x)
  pair (equiv (prod a p) (prod a q)) (totalAct a s t f) (app (bin (bin law a s) t f) h)

def conclusion (a b p q : Script) :=
  arr (arr a (arr b (equiv p q))) (equiv (prod a (prod b p)) (prod a (prod b q)))
def rule (i : Nat) := piT (U i) fun a => piT (U i) fun b =>
  piT (U i) fun p => piT (U i) fun q => conclusion a b p q
def replaceLast (i : Nat) := lam (totalType i) fun law =>
  lam (U i) fun a => lam (U i) fun b => lam (U i) fun p => lam (U i) fun q =>
  lam (arr a (arr b (equiv p q))) fun op =>
    preserve law a (prod b p) (prod b q) (lam a fun r => preserve law b p q (app op r))
def inputs (i : Nat) := arr (totalType i) (rule i)
theorem replaceLastTyped : Every .empty (replaceLast 0).read (inputs 0).read :=
  verified (t := replaceLast 0) (a := inputs 0) 80 (by unfold derivable; decide +kernel)


def op (i : Nat) := Expr.two .app (shift i (replaceLast 0).read) (totalProof i)
theorem opTyped (Γ : Env) (i : Nat) : Judges Γ (op i) (rule i).read :=
  (replaceLastTyped.closed i Γ).app (totalTyped Γ i)

end CocartRecord
end RSTT.FlatParameters.Derivation
