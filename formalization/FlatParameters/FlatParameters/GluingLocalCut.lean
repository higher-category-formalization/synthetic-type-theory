import FlatParameters.GluingInnerCut
import FlatParameters.GluingReindex

/-! Restricting sections by a predicate only uses its truth on a
test on which the target is local. The test can depend on the point.
The conversion between the two function types is constructed by
extension and has two explicit triangles. -/

namespace RSTT.FlatParameters.Derivation.GluingHorn.LocalCut
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 25000
set_option maxHeartbeats 4800000

def implies (w q r : Form) := arr w (arr q r)

def change (q r w d g l : Form) :=
  lam (arr q d) fun f => lam r fun y =>
    chosen l (lam w fun z => app f (two g z y))

def span (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun q => bind (U 0) fun r => bind (U 0) fun w => bind (U 0) fun d =>
  bind (implies w q r) fun f => bind (implies w r q) fun g =>
  bind (TT.localAt w d) (body q r w d f g)

def triangleType := span all fun q r w d f g l =>
  arr (mere q) (triangles (arr q d) (change r q w d f l) (change q r w d g l))

def triangleTerm := lam fe fun ext => lam recoverType fun get =>
  span lam fun q r w d f g l => lam (mere q) fun h => lam (arr q d) fun a =>
    let m := app (change q r w d g l) a
    let n := app (change r q w d f l) m
    let k := lam q fun x =>
      let p := lam w fun i => app m (two f i x)
      let b := lam w fun i =>
        let c := lam w fun j => app a (two g j (two f i x))
        let s := lam w fun j => ap a (two h (two g j (two f i x)) x)
        six get w d l c (app a x) s
      six get w d l p (app a x) b
    five ext q (const q d) n a k

def triArgs := arr fe (arr recoverType triangleType)

theorem triangleChecked : Every .empty (triangleTerm 0) (triArgs 0) :=
  validate (by unfold accepts; decide +kernel)

def triangleOp := evaluate (triangleTerm 0) extProof.read recoverOp

theorem triangleTyped : Every .empty triangleOp (triangleType 0) :=
  (triangleChecked.app feTyped).app recoverTyped

def along (a j p : Form) := lam a fun i => app p (app j i)
def test (a b j p : Form) := isEquiv (flatAt b p) (flatAt a (along a j p))
  (lam (flatAt b p) (along a j))
def pointwise (b d e : Form) := all b fun i => arr (app d i) (app e i)
def rowRule := all (U 0) fun a => all (U 0) fun b => all (arr a b) fun j =>
  all (arr b (U 0)) fun d => all (arr b (U 0)) fun e =>
  all (pointwise b e d) fun s => all (pointwise b d e) fun r =>
    arr (all b fun i => triangles (app e i) (app r i) (app s i))
      (arr (test a b j d) (test a b j e))

def rowFor (test : Form → Form → Form → Form) := factors all fun t h d e =>
  all (pointwise t e d) fun s => all (pointwise t d e) fun r =>
    arr (all t fun i => triangles (app e i) (app r i) (app s i))
      (arr (test t h d) (test t h e))

def before (t h : Form) := test (total t h) t (lam (total t h) fst)
def rowTerm := lam rowRule fun row => factors lam fun t h d e =>
  five row (total t h) t (lam (total t h) fst) d e

theorem rowReady : Every .empty (rowTerm 0) (arr rowRule (rowFor before) 0) :=
  validate (by unfold accepts; decide +kernel)

theorem rowSorted : Every .empty (rowFor orthogonal 0) (.univ 1) :=
  validate (by unfold accepts; decide +kernel)

theorem rowBeta : Conv (rowFor before 0) (rowFor orthogonal 0) :=
  ((conversion _ _ 85).get (by decide +kernel)).down

def onRows := Expr.two .app (rowTerm 0) rowOp
theorem onRowsTyped (Γ : Env) : Judges Γ onRows (rowFor orthogonal 0) :=
  ((rowReady.closed 0 Γ).app (rowTyped Γ)).conv (rowSorted.closed 0 Γ) rowBeta

def atEach (t w q r : Form) := all t fun i => implies (app w i) (app q i) (app r i)

def transferType := factors all fun t h q d =>
  all (arr t (U 0)) fun r => all (arr t (U 0)) fun w =>
    arr (predProp t r) (arr (localTest t w d)
      (arr (atEach t w q r) (arr (atEach t w r q)
        (arr (orthogonal t h (cutAt t q d)) (orthogonal t h (cutAt t r d))))))

def changeRule := all (U 0) fun q => all (U 0) fun r => all (U 0) fun w =>
  all (U 0) fun d => arr (implies w r q) (arr (TT.localAt w d) (arr (arr q d) (arr r d)))

def changeTerm := lam (U 0) fun q => lam (U 0) fun r => lam (U 0) fun w =>
  lam (U 0) fun d => lam (implies w r q) fun g => lam (TT.localAt w d) (change q r w d g)

def returns (c : Form) := span all fun q r w d f g l =>
  arr (mere q) (triangles (arr q d) (six c r q w d f l) (six c q r w d g l))

def transferTerm := lam (rowFor orthogonal) fun row => lam changeRule fun c => lam (returns c) fun tri =>
  factors lam fun t h q d => lam (arr t (U 0)) fun r => lam (arr t (U 0)) fun w =>
  lam (predProp t r) fun b => lam (localTest t w d) fun u =>
  lam (atEach t w q r) fun f => lam (atEach t w r q) fun g =>
  lam (orthogonal t h (cutAt t q d)) fun s =>
    let k := lam t fun i => two (six tri (app r i) (app q i) (app w i) (app d i)
      (app g i) (app f i)) (app u i) (app b i)
    let m := lam t fun i => six c (app r i) (app q i) (app w i) (app d i) (app f i) (app u i)
    let n := lam t fun i => six c (app q i) (app r i) (app w i) (app d i) (app g i) (app u i)
    four (four row t h (cutAt t q d) (cutAt t r d)) m n k s

def transferArgs := arr (rowFor orthogonal) (all changeRule fun c => arr (returns c) transferType)

theorem transferChecked : Every .empty (transferTerm 0) (transferArgs 0) :=
  validate (by unfold accepts; decide +kernel)

theorem changeChecked : Every .empty (changeTerm 0) (changeRule 0) :=
  validate (by unfold accepts; decide +kernel)

theorem returnsSorted : Every .empty (returns changeTerm 0) (.univ 1) :=
  validate (by unfold accepts; decide +kernel)

theorem changeBeta : Conv (triangleType 0) (returns changeTerm 0) :=
  by
    apply Conv.symm
    iterate 9 apply Conv.bind (.refl _)
    apply Conv.two _ (.refl _)
    apply Conv.two
    · exact .trans (.two (.trans (.two (.trans (.two (.trans (.two (.trans (.two (.beta) (.refl _)) .beta) (.refl _)) .beta) (.refl _)) .beta) (.refl _)) .beta) (.refl _)) .beta
    · apply Conv.two _ (.refl _)
      exact .trans (.two (.trans (.two (.trans (.two (.trans (.two (.trans (.two (.beta) (.refl _)) .beta) (.refl _)) .beta) (.refl _)) .beta) (.refl _)) .beta) (.refl _)) .beta

def transfer := Expr.two .app (evaluate (transferTerm 0) onRows (changeTerm 0)) triangleOp

theorem transferTyped (Γ : Env) : Judges Γ transfer (transferType 0) := by
  have s : Judges Γ (transferTerm 0) (transferArgs 0) := transferChecked.closed 0 Γ
  have c : Judges Γ (changeTerm 0) (changeRule 0) := changeChecked.closed 0 Γ
  have k := (triangleTyped.conv returnsSorted changeBeta).closed 0 Γ
  exact ((s.app (onRowsTyped Γ)).app c).app k

end RSTT.FlatParameters.Derivation.GluingHorn.LocalCut
