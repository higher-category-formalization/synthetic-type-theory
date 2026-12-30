import FlatParameters.LocalReduction

/-! The fixed-edge result and the conditional statement about the
actual `TT.hasLocal`. The fiber in the comparison retains the start path. -/
namespace RSTT.FlatParameters.LocalSelection
open TT Derivation
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

open Form

def prop (t : Form) := all t fun u => all t fun v => eq u v
def choices (a x : Form) := sum (TT.dsections a) fun f =>
  prod (eq (app f lo) x) (TT.localEdge a f)
def pointed (a x : Form) := sum (TT.dsections a) fun f => eq (app f lo) x
def point (a x v : Form) := pair (pointed a x) (fst v) (fst (snd v))
def compared (a : Form) := all (app a lo) fun x =>
  all (choices a x) fun v => all (choices a x) fun w => eq (point a x v) (point a x w)

def each (a : Form) := all (app a lo) fun x => prop (choices a x)
def onEdge (a : Form) := all (TT.dsections a) fun f => prop (TT.localEdge a f)
def statement (b : Form → Form) := all (pow (U 0)) b 0
def lose (a : Form) := arr (each a) (compared a)
def recover (a : Form) := arr (compared a) (each a)
def unique (a : Form) := arr (compared a) (prop (TT.hasLocal a))

theorem edgeBeta : Conv (.bind .pi edge edgeProp) (statement onEdge) :=
  ((conversion _ _ 70).get (by decide +kernel)).down

theorem atBeta : Conv atInputs (each (free 0) 1) :=
  ((conversion _ _ 70).get (by decide +kernel)).down

theorem pathsBeta : Conv paths (compared (free 0) 1) :=
  ((conversion _ _ 70).get (by decide +kernel)).down

theorem liftsBeta : Conv lifts TT.localTest :=
  ((conversion _ _ 70).get (by decide +kernel)).down

theorem localEdgeProp (Γ : Env) : Judges Γ (raw Selection.localProof) (statement onEdge) :=
  (edgePropTyped Γ).conv (closed (TT.checked 115 rfl) Γ : Judges Γ (statement onEdge) (.univ 1))
    edgeBeta

theorem forget (Γ : Env) : Judges Γ (raw Selection.necessary) (statement lose) :=
  (necessary Γ).conv (closed (TT.checked 135 rfl) Γ : Judges Γ (statement lose) (.univ 1))
    (.bind (.refl _) (.bind atBeta (convWk pathsBeta)))

theorem reattach (Γ : Env) : Judges Γ (raw Selection.sufficient) (statement recover) :=
  (sufficient Γ).conv (closed (TT.checked 135 rfl) Γ : Judges Γ (statement recover) (.univ 1))
    (.bind (.refl _) (.bind pathsBeta (convWk atBeta)))

theorem uniqueLifts (Γ : Env) : Judges Γ (raw Selection.liftProof) (statement unique) :=
  (conclude Γ).conv (closed (TT.checked 135 rfl) Γ : Judges Γ (statement unique) (.univ 1))
    (.bind (.refl _) (.bind pathsBeta (convWk (Test.propCongr liftsBeta))))

end RSTT.FlatParameters.LocalSelection
