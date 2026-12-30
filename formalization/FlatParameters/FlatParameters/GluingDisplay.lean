import FlatParameters.GluingDependent
import FlatParameters.LocalGluing

/-! The restriction of a gluing family indexed by B is controlled by its
base and the conditionally defined sections over each base section. -/

namespace RSTT.FlatParameters.Derivation.GluingHorn
open TT Script Limits LocalFamilies
open Sorting (bin)
set_option maxRecDepth 22000
set_option maxHeartbeats 3400000

def whenAt (b d q f : Script) := lam b fun i => arr (app q i) (bin d i (app f i))
def aboveAt (b c d q : Script) := lam b fun i =>
  lam c fun x => arr (app q i) (overFiber c (app d i) x)
def gluedRow (b c d q : Script) := lam b fun i => gl c (app d i) (app q i)

def forSection (a b j c d q : Script) :=
  piT (arr b c) fun f => relativeAt a b j (whenAt b d q f)
def withCondition (n : Nat) (bind : Script → (Script → Script) → Script)
    (op : Script → Script → Script → Script → Script → Script → Script) :=
  displayShape n bind fun a b j c d => bind (arr b (U n)) (op a b j c d)

def displayLaw := withCondition 0 piT fun a b j c d q =>
  arr (orth a b j c) (arr (forSection a b j c d q) (relativeAt a b j (totalAt b c (aboveAt b c d q))))

def comparisonType := piT (U 0) fun c => piT (arr c (U 0)) fun d =>
  piT (U 0) fun w => piT c fun x => equiv (arr w (app d x)) (arr w (overFiber c d x))
def overMaps := lam (postType 0) fun post => lam fiberSpec fun fiber =>
  lam (U 0) fun c => lam (arr c (U 0)) fun d =>
  lam (U 0) fun w => lam c fun x =>
    let l := app d x
    let r := overFiber c d x
    let e := app (bin fiber c d) x
    pair (equiv (arr w l) (arr w r)) (Derivation.post w l (fst e)) (bin (bin post w l) r e)
def compareArgs := arr (postType 0) (arr fiberSpec comparisonType)

theorem compareChecked : Every .empty overMaps.read compareArgs.read :=
  verified (t := overMaps) (a := compareArgs) 36 (by unfold derivable; decide +kernel)

def displayTerm := lam (totalLaw 0) fun total => lam (changeType 0) fun change =>
  lam comparisonType fun overMaps => withCondition 0 lam fun a b j c d q =>
  lam (orth a b j c) fun h => lam (forSection a b j c d q) fun v =>
    let p := aboveAt b c d q
    let bySection := lam (arr b c) fun f =>
      let u := lam b fun i => bin (bin overMaps c (app d i)) (app q i) (app f i)
      bin (Limits.lift change a b j (whenAt b d q f) (overSection b p f)) u (app v f)
    bin (Limits.lift total a b j c p) h bySection

def displayArgs := arr (totalLaw 0) (arr (changeType 0)
  (arr comparisonType displayLaw))

theorem displayChecked : Every .empty displayTerm.read displayArgs.read :=
  verified (t := displayTerm) (a := displayArgs) 52 (by unfold derivable; decide +kernel)

def compareOp := evaluate (shift 0 overMaps.read) (shift 0 postProof.read) fiberProof
def displayOp := Expr.two .app (evaluate (shift 0 displayTerm.read) displayTotal replace) compareOp

theorem rawDisplayTyped (Γ : Env) : Judges Γ displayOp displayLaw.read := by
  have k : Judges Γ (shift 0 overMaps.read)
      ((postType 0).read.fn (fiberSpec.read.fn comparisonType.read)) := compareChecked.closed 0 Γ
  have v : Judges Γ (shift 0 displayTerm.read)
      ((totalLaw 0).read.fn ((changeType 0).read.fn
        (comparisonType.read.fn displayLaw.read))) := displayChecked.closed 0 Γ
  exact ((v.applyFn (GluingHorn.totalTyped Γ)).applyFn (replaceTyped Γ)).applyFn
    ((k.applyFn (postTyped.closed 0 Γ)).applyFn (LocalFamilies.fiberTyped Γ))

def literalLaw := withCondition 0 piT fun a b j c d q =>
  arr (orth a b j c) (arr (forSection a b j c d q) (relativeAt a b j (gluedRow b c d q)))

theorem literalSorted : Every .empty literalLaw.read (.univ 1) :=
  verified (t := literalLaw) (a := U 1) 54 (by unfold derivable; decide +kernel)

theorem literalBeta : Conv displayLaw.read literalLaw.read := by
  iterate 8 apply Conv.bind (.refl _)
  refine byTop ?_ ?_ rfl rfl
  · exact .bind (.refl _) (.trans .beta (.trans
      (.bind (.refl _) (.trans (.two .beta (.refl _)) .beta)) (.symm .beta)))
  · exact .bind (.refl _) (.trans .beta (.trans .beta (.trans
      (.bind (.refl _) (.trans (.two .beta (.refl _)) .beta)) (.symm (.trans .beta .beta)))))

theorem displayTyped (Γ : Env) : Judges Γ displayOp literalLaw.read :=
  (rawDisplayTyped Γ).conv (literalSorted.closed 0 Γ) literalBeta

end RSTT.FlatParameters.Derivation.GluingHorn
