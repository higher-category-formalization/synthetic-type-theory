import FlatParameters.DiagonalCutDetection

/-! Extend pointwise values from the diagonal and exhibit the section equivalence. -/

namespace RSTT.FlatParameters.Derivation.DiagonalCut
open TT TT.Form TT.Induction Disjunction
open ShortEdges (Frame setup applyFrame)
open GluingHorn (total rim orthogonal restr flatAt cutAt predProp simpleOn)
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

open Matching (covers normType normalize equivalence)

def extend (d : Frame) (h s p f : Form) := lam (face d) fun z =>
  let t := fst z
  let i := fst t
  let w := diag d h i
  let e := two s w (refl i)
  let k := chain 0 d.source w w t (back 0 d.source w w e) (two s t (snd z))
  carry 0 d.source p w (app f i) t k
def ontoType := inputs all fun d h _ p =>
  covers (marked d p) (rows d h p) (evalDiag d h p)
def ontoTerm := lam GluingHorn.fe fun ext => lam normType fun norm =>
  inputs lam fun d h s p => lam (rows d h p) fun f =>
    let r := evalDiag d h p
    let x := extend d h s p f
    let l := lam d.i fun i =>
      let w := diag d h i
      five norm d.source p w (app f i) (two s w (refl i))
    let e := five ext d.i (lam d.i fun i => app p (diag d h i)) (app r x) f l
    pair (Form.fiber (marked d p) r f) x e
def ontoArgs := arr GluingHorn.fe (arr normType ontoType)
theorem ontoChecked : Every .empty (ontoTerm 0) (ontoArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def ontoOp := evaluate (ontoTerm 0) extProof.read (normalize 0)
theorem ontoReady : Every .empty ontoOp (ontoType 0) :=
  (ontoChecked.app GluingHorn.feTyped).app Matching.normChecked

def evalType := params all fun d h => all (arr d.source (U 0)) fun p =>
  isEquiv (marked d p) (rows d h p) (evalDiag d h p)
def evalTerm := lam equivalence fun equiv => lam straightType fun line =>
  lam separated fun inj => lam ontoType fun cover =>
  params lam fun d h => lam (arr d.source (U 0)) fun p =>
    let use := fun k => two (alongFrame k d h) (alongFrame line d h) p
    five equiv (marked d p) (rows d h p) (evalDiag d h p) (use inj) (use cover)
def evalArgs := arr equivalence (arr straightType (arr separated (arr ontoType evalType)))
theorem evalChecked : Every .empty (evalTerm 0) (evalArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def evalOp := evaluate (evaluate (evalTerm 0) Matching.invOp straightOp) seeOp ontoOp
theorem evalTyped (Γ : Env) : Judges Γ evalOp (evalType 0) := by
  have k : Judges Γ (evalTerm 0) (evalArgs 0) := evalChecked.closed 0 Γ
  have l : Judges Γ straightOp (straightType 0) := straightReady.closed 0 Γ
  have m : Judges Γ seeOp (separated 0) := seeReady.closed 0 Γ
  have n : Judges Γ ontoOp (ontoType 0) := ontoReady.closed 0 Γ
  exact (((k.app (Matching.invTyped Γ)).app l).app m).app n

end RSTT.FlatParameters.Derivation.DiagonalCut
