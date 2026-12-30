import FlatParameters.GluingCutPoint

/-! Check the pointwise computations against the extension term.
For a canonical extension the restriction path is reflexivity, so
the overlap specializes to the same comparison on every face. -/

namespace RSTT.FlatParameters.Derivation.GluingHorn
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 24000
set_option maxHeartbeats 4500000

def applyTerm (z t h q d w l r m c j s b : Form) :=
  six (six z t h q d w l) r m c j s b
def atBoundary (z : Form) := tested all fun t h q d w l r m c j =>
  all (rim t h (cutAt t q d)) fun s => all (dataAt t h q d s) fun b =>
  all t fun i => all (app q i) fun v => all (app h i) fun x =>
    eq (two (applyTerm z t h q d w l r m c j s b) i v) (two s (pair (total t h) i x) v)

def atSection (z : Form) := tested all fun t h q d w l r m c j =>
  let a := cutAt t q d
  all (flatAt t a) fun f => all t fun i => all (app q i) fun v =>
    let s := app (restr t h a) f
    let b := canonical t h q d f
    eq (two (applyTerm z t h q d w l r m c j s b) i v) (two f i v)

def both (z : Form) := arr (atBoundary z) (arr (atSection z)
  (all (U 1) fun x => arr (all extended fun u => arr (atBoundary u) (arr (atSection u) x)) x))

def packRule := all extended both

def packTerm := lam extended fun z => lam (atBoundary z) fun b => lam (atSection z) fun a =>
  lam (U 1) fun x => lam (all extended fun u => arr (atBoundary u) (arr (atSection u) x)) fun k =>
    three k z b a

theorem packChecked : Every .empty (packTerm 0) (packRule 0) :=
  validate (by unfold accepts; decide +kernel)

def implementation (k : Form) := two extendTerm overlapTerm k
def evaluated := all method fun k => both (implementation k)
def packed := lam (arr method extended) fun u => lam packRule fun a =>
  lam method fun k => app a (app u k)

def packedType := all (arr method extended) fun u =>
  arr packRule (all method fun k => both (app u k))

theorem packedChecked : Every .empty (packed 0) (packedType 0) :=
  validate (by unfold accepts; decide +kernel)

def prepared := two packed (app extendTerm overlapTerm) packTerm
theorem preparedChecked : Every .empty (prepared 0) (evaluated 0) :=
  (packedChecked.app (extendChecked.app overlapChecked)).app packChecked

def conclusion :=
  all (U 1) fun x => arr (all extended fun u => arr (atBoundary u) (arr (atSection u) x)) x

def beforeBeta := all method fun k =>
  arr (pointRight overlapTerm k) (arr (rawPoint k) conclusion)

theorem beforeBetaType : Every .empty (beforeBeta 0) (.univ 2) :=
  validate (by unfold accepts; decide +kernel)

theorem computes : Conv (evaluated 0) (beforeBeta 0) :=
  ((conversion _ _ 112).get (by decide +kernel)).down

theorem ready : Every .empty (prepared 0) (beforeBeta 0) :=
  preparedChecked.conv beforeBetaType computes

end RSTT.FlatParameters.Derivation.GluingHorn
