import FlatParameters.MatchingExtend

/-! Two markings agree if they agree on the side. First
compare their values at the canonical proof, then transport the
entire comparison. -/

namespace RSTT.FlatParameters.Derivation.Matching
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

open ShortEdges (Frame setup applyFrame)

def injectSide := lam GluingHorn.fe fun ext => lam Relative.identifyType fun see =>
  setup lam fun d => lam (origin d) fun k => lam (arr d.source (U 0)) fun p =>
  lam (markedAt d p) fun f => lam (markedAt d p) fun g =>
  lam (eq (app (run d p) f) (app (run d p) g)) fun r =>
    let m := lam d.source fun z => eq (app f z) (app g z)
    let u := lam d.source fun z => arr (zero d z) (app p z)
    let atBot := lam d.i fun i =>
      let o := eq d.b d.b
      let w := base d i
      let d₀ := lam d.i fun j => app p (base d j)
      let h := two (Relative.pointwise d.i d₀ (app (run d p) f) (app (run d p) g)) r i
      app (six see o (two d.s d.b d.b) (const o (app p w)) (refl d.b) (app f w) (app g w)) h
    let c := lam d.source fun z => lam (zero d z) fun q =>
      let t := carry 0 d.source m (base d (fst z)) (app atBot (fst z)) z (two k z q)
      let l := app (lam (eq (app f z) (app g z)) id) t
      ap (lam (arr (zero d z) (app p z)) fun v => app v q) l
    let w := lam d.source fun z =>
      five ext (zero d z) (const (zero d z) (app p z)) (app f z) (app g z) (app c z)
    five ext d.source u f g w
def injectSideType := setup all fun d => arr (origin d)
  (all (arr d.source (U 0)) fun p => separation (markedAt d p) (run d p))
def injectSideArgs := arr GluingHorn.fe (arr Relative.identifyType injectSideType)
theorem injectSideChecked : Every .empty (injectSide 0) (injectSideArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def seeOp := evaluate (injectSide 0) extProof.read Relative.identifyOp
theorem seeReady : Every .empty seeOp (injectSideType 0) :=
  (injectSideChecked.app GluingHorn.feTyped).app Relative.identifyReady

def sideTerm := lam equivalence fun inv => lam originType fun start =>
  lam injectSideType fun l => lam ontoType fun r =>
  setup lam fun d => lam (arr d.source (U 0)) fun p =>
    let apply := fun x => two (applyFrame x d) (applyFrame start d) p
    five inv (markedAt d p) (markedSide d p) (run d p) (apply l) (apply r)

def sideType := setup all fun d => all (arr d.source (U 0)) fun p =>
  isEquiv (markedAt d p) (markedSide d p) (run d p)
def sideArgs := arr equivalence (arr originType (arr injectSideType (arr ontoType sideType)))
theorem sideChecked : Every .empty (sideTerm 0) (sideArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def sideOp := evaluate (evaluate (sideTerm 0) invOp originOp) seeOp ontoOp
theorem sideTyped (Γ : Env) : Judges Γ sideOp (sideType 0) := by
  have k : Judges Γ (sideTerm 0) (sideArgs 0) := sideChecked.closed 0 Γ
  have o : Judges Γ originOp (originType 0) := originReady.closed 0 Γ
  have i : Judges Γ seeOp (injectSideType 0) := seeReady.closed 0 Γ
  have z : Judges Γ ontoOp (ontoType 0) := ontoReady.closed 0 Γ
  exact (((k.app (invTyped Γ)).app o).app i).app z

end RSTT.FlatParameters.Derivation.Matching
