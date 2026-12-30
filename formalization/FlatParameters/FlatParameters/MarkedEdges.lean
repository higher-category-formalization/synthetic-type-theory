import FlatParameters.InitialCriterion
import FlatParameters.LocalCriterion

/-! Instantiate the marked boundary calculation on the actual dependent
triangles of an arbitrary line of small types. -/
namespace RSTT.FlatParameters.LocalSelection
open TT Derivation
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

def vertAt := input fun s a p t r => Script.piT a fun x =>
  Script.piT (Script.fiberT s p x) fun v =>
    Script.equiv (Selection.localAt s p t r (Script.fst v)) (Vertical.initial 0 s a p t r x v)

def vertProof := Expr.bind .lam edge
  (Expr.two .app (evaluate (evaluate (Vertical.criterion 0) (sections 1) (base 1))
    (evaluateAtZero 1) (triangles 1)) (restriction 1))

theorem vertTyped (Γ : Env) : Judges Γ vertProof (.bind .pi edge vertAt) := by
  have k := Vertical.criterionTyped (Γ.bind edge) 0
  have q := ((k.app (sectionsTyped Γ)).app (baseTyped Γ)).app (evalTyped Γ)
  exact .lam (edgeTyped Γ) ((q.app (trianglesTyped Γ)).app (restrictionTyped Γ))

open Form
def vertical (a x : Form) := sum (TT.dtriangle a) fun t => eq (app (TT.side t) lo) x
def marked (a x : Form) := sum (TT.boundary a) fun b => eq (app (fst b) lo) x
def forgetMark (a x : Form) := lam (vertical a x) fun t =>
  pair (marked a x) (app (TT.toBoundary a) (fst t)) (snd t)

def matchAt (a x v w : Form) :=
  let u := app (fst v) lo
  let z := app (fst w) lo
  app (TT.Induction.induction 0 (app a lo) z
    (lam (app a lo) fun y => lam (eq z y) fun _ => arr (eq u y) (eq u z))
    (lam (eq u z) id) x (snd w)) (snd v)

def label (a x v w : Form) := pair (marked a x)
  (TT.sides a (fst v) (fst w) (matchAt a x v w)) (snd v)
def maps (a x v w : Form) := Form.fiber (vertical a x) (forgetMark a x) (label a x v w)
def initial (a x v : Form) := all (pointed a x) fun w => contr (maps a x v w)

def iffInitial (a : Form) := all (app a lo) fun x => all (pointed a x) fun v =>
  let l := TT.localEdge a (fst v)
  let k := initial a x v
  sum (arr l k) (isEquiv l k)

def locRaw := (Selection.localAt (code sections) (code evaluateAtZero) (code triangles)
  (code restriction) (Script.fst (Script.free 2)) 3).raw
def argsD := Script.fiberT (code sections) (code evaluateAtZero) (Script.free 1)
def mapRaw := (Vertical.edges 0 (code sections) (code base) (code evaluateAtZero) (code triangles)
  (code restriction) (Script.free 1) (Script.free 2) (Script.free 3) 4).raw

theorem pointedBeta : Conv (argsD 2).raw (pointed (free 0) (free 1) 2) :=
  ((conversion _ _ 30).get (by decide +kernel)).down
theorem localBeta : Conv locRaw (TT.localEdge (free 0) (fst (free 2)) 3) :=
  ((conversion _ _ 60).get (by decide +kernel)).down
def markedD := Vertical.full bound (Vertical.mark (code sections) (code evaluateAtZero) (Script.free 1))
def pointedB := Vertical.flagged (code sections) (code evaluateAtZero) (Script.free 1)
def verticalD := Vertical.vertical (code sections) (code evaluateAtZero)
  (code triangles) (code restriction) (Script.free 1)
def projectD := Vertical.forget (code sections) (code evaluateAtZero)
  (code triangles) (code restriction) (Script.free 1)
def pathD := Vertical.common 0 (code base) (code evaluateAtZero) (Script.free 1)
  (Script.free 2) (Script.free 3)
def labelD := Vertical.label 0 (code sections) (code base) (code evaluateAtZero)
  (Script.free 1) (Script.free 2) (Script.free 3)
theorem markBeta : Conv (markedD 5).raw (marked (free 0) (free 1) 5) :=
  .bind (convWk (convWk (convWk (convWk boundBeta.symm))))
    (.trans .beta (.two .beta (.refl _)))
theorem verticalBeta : Conv (verticalD 4).raw (vertical (free 0) (free 1) 4) :=
  .bind (.refl _) (.trans .beta (.two
    (.trans .beta (.two (.trans (.one .beta) .fst) (.refl _))) (.refl _)))
theorem projectBeta : Conv (projectD 4).raw (forgetMark (free 0) (free 1) 4) :=
  .bind verticalBeta (.pack markBeta (.refl _) (.refl _))
theorem pathBeta : Conv (pathD 4).raw (matchAt (free 0) (free 1) (free 2) (free 3) 4) :=
  ((conversion _ _ 45).get (by decide +kernel)).down
theorem labelBeta : Conv (labelD 4).raw (label (free 0) (free 1) (free 2) (free 3) 4) := by
  have b := convWk (convWk (convWk boundBeta.symm))
  exact .pack (.bind b (.two .beta (.refl _))) (.pack b (.refl _)
    (.pack (.bind (.refl _) (.two .beta .beta)) (.refl _) pathBeta)) (.refl _)

theorem mapBeta : Conv mapRaw (maps (free 0) (free 1) (free 2) (free 3) 4) :=
  .bind verticalBeta (.two (.two (convWk projectBeta) (.refl _)) (convWk labelBeta))

theorem contractCongr {a b : Expr} (h : Conv a b) :
    Conv (TT.contraction a) (TT.contraction b) :=
  .bind h (.bind (convWk h) (.refl _))

theorem equivCongr {a b c d : Expr} (h : Conv a c) (e : Conv b d) :
    Conv (equivType a b) (equivType c d) :=
  .bind (.bind h (convWk e)) (.bind (convWk e)
    (contractCongr (.bind (convWk (convWk h)) (.refl _))))

theorem vertBeta : Conv (.bind .pi edge vertAt) (statement iffInitial) :=
  .bind (.refl _) (.bind (.refl _) (.bind pointedBeta
    (equivCongr localBeta (.bind (convWk pointedBeta) (contractCongr mapBeta)))))

end RSTT.FlatParameters.LocalSelection
