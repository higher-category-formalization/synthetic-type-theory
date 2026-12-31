import FlatParameters.Fiber38Assemble

/-! Cancellation on fixed-endpoint fibers. Both the decoder
and the map to records are required to be embeddings. -/
namespace RSTT.FlatParameters.Derivation.Fiber38
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 36000
set_option maxHeartbeats 6400000
set_option pp.maxSteps 2000

def rule := params all fun i l r t d m =>
  arr (emb t (U 0) d) (arr (uniqueRecords i l r t d m) (conclusion i l r t d m))
def inputs := arr start (arr recovery (arr endpointRule (arr combine rule)))
def proof := lam start fun s => lam recovery fun k => lam endpointRule fun h =>
  lam combine fun p => params lam fun i l r t d m =>
  lam (emb t (U 0) d) fun e => lam (uniqueRecords i l r t d m) fun j =>
    let atArgs := fun w => six w i l r t d m
    let z := app (atArgs k) (app (atArgs s) e)
    three (atArgs p) j (fst z) (two (atArgs h) (fst z) (snd z))

theorem proofChecked : Every .empty (proof 0) (inputs 0) :=
  validate (by unfold accepts; decide +kernel)
def op := evaluate (evaluate (proof 0) startOp (recoveryBody 0)) (endpointBody 0) combineOp
theorem typed : Every .empty op (rule 0) :=
  (((proofChecked.app startTyped).app recoveryChecked).app endpointChecked).app combineTyped
end RSTT.FlatParameters.Derivation.Fiber38
