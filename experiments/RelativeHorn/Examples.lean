import FlatParameters.RelativePackage

/-! Clients of the general comparison, including both boundary equations. -/
namespace RSTT.FlatParameters.Derivation.RelativeTests
open TT TT.Form TT.Induction Disjunction

def compare :=
  all (U 0) fun t => arr (TT.segal t) (all (arr TT.simplex t) fun f =>
  all (arr TT.simplex t) fun g =>
  all (all Form.I fun i => eq (app f (app TT.edge01 i)) (app g (app TT.edge01 i))) fun l =>
  all (all Form.I fun i => eq (app f (app TT.edge12 i)) (app g (app TT.edge12 i))) fun r =>
    let u := app TT.edge01 Form.hi
    let v := app TT.edge12 Form.lo
    let turn := fun h => lam (Form.le Form.lo Form.hi) fun q =>
      app h (TT.triangleAt Form.hi Form.lo q)
    let z := four (constant .orderUnique) Form.lo Form.hi
      (app (constant .botLe) Form.hi) (app (constant .leTop) Form.lo)
    arr (eq (chain 0 t (app f u) (app g u) (app g v) (app l Form.hi) (ap (turn g) z))
      (chain 0 t (app f u) (app f v) (app g v) (ap (turn f) z) (app r Form.lo)))
    (sum (all TT.simplex fun x => eq (app f x) (app g x)) fun h =>
      Form.prod
        (all Form.I fun i => eq (app h (app TT.edge01 i)) (app l i))
        (all Form.I fun i => eq (app h (app TT.edge12 i)) (app r i))))

example (Γ : Env) : Judges Γ Relative.solve (compare 0) :=
  Relative.solveTyped Γ

def localPaths :=
  all (U 0) fun x => all (U 0) fun y => all (arr x y) fun j =>
  all (U 0) fun a => arr (TT.restrictAt x y j a)
    (all (arr y a) fun f => all (arr y a) fun g =>
    let k := lam (arr y a) fun h => compose x h j
    all (all x fun u => eq (two k f u) (two k g u)) fun b =>
    sum (all y fun t => eq (app f t) (app g t)) fun h =>
      all x fun i => eq (app h (app j i)) (app b i))

example : Every .empty Relative.restrictOp (localPaths 0) :=
  Relative.restrictReady


open Relative.Shift

def eventual (f i : Form) :=
  all Form.I fun j => eq (app f (two (constant .join) j i)) (app f Form.hi)

def atLower (h i : Form) :=
  all Form.I fun j =>
    eq (app h (app TT.edge01 (two (constant .join) j i))) (app h (app TT.edge01 Form.hi))

def atUpper (h i : Form) :=
  all Form.I fun j =>
    eq (app h (app TT.edge12 (two (constant .join) j i))) (app h (app TT.edge12 Form.hi))

def diagonalClip (h i : Form) :=
  all Form.I fun j =>
    eq (app h (app TT.diagonal j)) (app h (app TT.diagonal (two (constant .meet) j i)))

def moveRight :=
  all (U 0) fun t => arr (TT.segal t)
  (all (arr TT.simplex t) fun h => all Form.I fun i =>
    arr (atLower h i) (eq (app h (app TT.diagonal i)) (app h (app TT.edge12 i))))

example (Γ : Env) : Judges Γ Relative.Shift.point (moveRight 0) :=
  pointResult Γ

def upperSegment :=
  all (U 0) fun t => arr (TT.segal t)
  (all (arr TT.simplex t) fun h => all Form.I fun i =>
    arr (atLower h i) (all Form.I fun j => arr (eq (two (constant .join) j i) j)
      (eq (app h (app TT.diagonal j)) (app h (app TT.edge12 j)))))

example (Γ : Env) : Judges Γ segment (upperSegment 0) :=
  segmentResult Γ

def clamp :=
  all (U 0) fun t => arr (TT.segal t)
  (all (arr Form.I t) fun f => all Form.I fun i => arr (eventual f i)
    (all Form.I fun j => eq (app f j) (app f (two (constant .meet) j i))))

example (Γ : Env) : Judges Γ clip (clamp 0) :=
  clipResult Γ

def clampLong :=
  all (U 0) fun t => arr (TT.segal t)
  (all (arr TT.simplex t) fun h => all Form.I fun i =>
    arr (atLower h i) (arr (atUpper h i) (diagonalClip h i)))

example (Γ : Env) : Judges Γ long (clampLong 0) :=
  longResult Γ

def packWithClip :=
  all (U 0) fun t => arr (TT.segal t)
  (all (arr Form.I t) fun x => all (arr Form.I t) fun y =>
    all (eq (app x Form.hi) (app y Form.lo)) fun p => all Form.I fun i =>
    arr (eventual x i) (arr (eventual y i)
      (sum (Seam.target t x y p) fun z => diagonalClip (fst z) i)))

example (Γ : Env) : Judges Γ packed (packWithClip 0) :=
  packedResult Γ

end RSTT.FlatParameters.Derivation.RelativeTests
