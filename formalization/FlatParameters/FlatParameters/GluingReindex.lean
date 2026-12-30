import FlatParameters.GluingRetract

/-! Change of fibers for dependent restriction. Both section maps
commute with precomposition by reduction. Only the counit of the
pointwise equivalence is used. -/

namespace RSTT.FlatParameters.Derivation.GluingHorn
open TT Script Sorting Limits
set_option maxRecDepth 20000
set_option maxHeartbeats 3100000

def change (b d e : Script) := piT b fun i => equiv (app d i) (app e i)
def family (b d e : Script) := piT b fun i => arr (app d i) (app e i)
def send (b d u : Script) := lam (rows b d) fun f => lam b fun i => bin u i (app f i)
def retr (b e s r : Script) := piT b fun i => undoOn (app e i) (app s i) (app r i)
def returnAt (ext b d e s r p g : Script) :=
  let y := app (send b d r) (app (send b e s) g)
  app (toExt ext b e y g) (lam b fun i => bin p i (app g i))

def rowType (n : Nat) := piT (U n) fun a => piT (U n) fun b => piT (arr a b) fun j =>
  piT (arr b (U n)) fun d => piT (arr b (U n)) fun e =>
  piT (family b e d) fun s => piT (family b d e) fun r =>
    arr (retr b e s r) (arr (relativeAt a b j d) (relativeAt a b j e))

def rowBody (n : Nat) := lam (extType n) fun ext => lam (retractType n) fun rt =>
  lam (U n) fun a => lam (U n) fun b => lam (arr a b) fun j =>
  lam (arr b (U n)) fun d => lam (arr b (U n)) fun e =>
  lam (family b e d) fun s => lam (family b d e) fun r =>
  lam (retr b e s r) fun p => lam (relativeAt a b j d) fun h =>
    let x := Limits.along a j d
    let y := Limits.along a j e
    let t := Limits.along a j s
    let w := Limits.along a j r
    let f := pull a b j d
    let g := pull a b j e
    let k := bin (bin (bin rt (rows b d) (rows a x)) (rows b e) (rows a y)) f g
    let m := bin (bin k (send b e s) (send a y t)) (send b d r) (send a x w)
    let z := bin (app m h) (lam (rows b e) (returnAt ext b d e s r p))
      (lam (rows a y) (returnAt ext a x y t w (Limits.along a j p)))
    bin z (lam (rows b e) fun i => refl (app (send a y t) (app g i)))
      (lam (rows b d) fun i => refl (app (send a x w) (app f i)))
def rowInputs (n : Nat) := arr (extType n) (arr (retractType n) (rowType n))

theorem rowChecked : Every .empty (rowBody 0).read (rowInputs 0).read :=
  verified (t := rowBody 0) (a := rowInputs 0) 95 (by unfold derivable; decide +kernel)

def rowOp := evaluate (shift 0 (rowBody 0).read) (shift 0 extProof.read) retractOp
theorem rowTyped (Γ : Env) : Judges Γ rowOp (rowType 0).read := by
  have h : Judges Γ (shift 0 (rowBody 0).read)
      ((extType 0).read.fn ((retractType 0).read.fn (rowType 0).read)) := rowChecked.closed 0 Γ
  exact (h.applyFn (functionExtensionality Γ 0)).applyFn (retractTyped Γ)

def changeType (n : Nat) := piT (U n) fun a => piT (U n) fun b => piT (arr a b) fun j =>
  piT (arr b (U n)) fun d => piT (arr b (U n)) fun e =>
    arr (change b d e) (arr (relativeAt a b j d) (relativeAt a b j e))

def changeBody (n : Nat) := lam (rowType n) fun row =>
  lam (U n) fun a => lam (U n) fun b => lam (arr a b) fun j =>
  lam (arr b (U n)) fun d => lam (arr b (U n)) fun e =>
  lam (change b d e) fun u =>
    let s := lam b fun i => lam (app e i) (inverse (snd (app u i)))
    let r := lam b fun i => fst (app u i)
    let p := lam b fun i => lam (app e i) (counit (snd (app u i)))
    app (bin (Limits.lift row a b j d e) s r) p
def changeInputs (n : Nat) := arr (rowType n) (changeType n)

theorem changeChecked : Every .empty (changeBody 0).read (changeInputs 0).read :=
  verified (t := changeBody 0) (a := changeInputs 0) 95 (by unfold derivable; decide +kernel)

def replace := Expr.two .app (shift 0 (changeBody 0).read) rowOp
theorem replaceTyped (Γ : Env) : Judges Γ replace (changeType 0).read := by
  have h : Judges Γ (shift 0 (changeBody 0).read)
      ((rowType 0).read.fn (changeType 0).read) := changeChecked.closed 0 Γ
  exact h.applyFn (rowTyped Γ)

end RSTT.FlatParameters.Derivation.GluingHorn
