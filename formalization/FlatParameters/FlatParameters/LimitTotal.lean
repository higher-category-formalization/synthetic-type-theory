import FlatParameters.LimitTriangles

/-! A dependent orthogonality criterion for restriction of sections of a total space. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Limits
open Script Sorting

def displaySumType (n : Nat) := displayShape n piT fun a b j t p =>
  arr (orth a b j t) (arr (displayRelative a b j t p)
    (eqv (totalRows b t p) (totalRows a t (along a j p)) (totalRes a b j t p)))

def sumBody (n : Nat) := lam (extendType n) fun ext => lam (chosenType n) fun ch =>
  lam (leftType n) fun l => lam (rightType n) fun r => lam (qinvType n) fun q =>
  displayShape n lam fun a b j t p =>
    lam (orth a b j t) fun h => lam (displayRelative a b j t p) fun k =>
    let v := app (lift ext a b j t p) k
    let args := fun op => bin (lift op a b j t p) h (fst v)
    let f := totalRes a b j t p
    let g := back a j t p h (fst v)
    let law := app (args ch) (snd v)
    bin (bin (bin q (totalRows b t p) (totalRows a t (along a j p))) f g) (app (args l) law) (args r)
def sumInputs (n : Nat) := arr (extendType n) (arr (chosenType n) (arr (leftType n)
   (arr (rightType n) (arr (qinvType n) (displaySumType n)))))
theorem sumBodyTyped : Every .empty (sumBody 0).read (sumInputs 0).read :=
  verified (t := sumBody 0) (a := sumInputs 0) 80 (by unfold derivable; decide +kernel)

def sum := bin (bin (sumBody 0) extend choose) left right
theorem sumTyped : Every .empty sum.read (arr (qinvType 0) (displaySumType 0)).read :=
  (((sumBodyTyped.app extendTyped).app chooseTyped).app leftTyped).app rightTyped

def displayTotal := Expr.two .app (shift 0 sum.read) (qinvRule 0).read
theorem displayTotalTyped (Γ : Env) : Judges Γ displayTotal (displaySumType 0).read := by
  have h : Judges Γ (shift 0 sum.read) ((qinvType 0).read.fn (displaySumType 0).read) := sumTyped.closed 0 Γ
  exact h.applyFn (qinv Γ 0)

/-! A family constant in the index gives ordinary locality of Σ T P. -/

def sections (a p f : Script) := piT a fun i => app p (app f i)
def overPre (a b j p f : Script) := lam (sections b p f) (along a j)
def relative (a b j t p : Script) := piT (arr b t) fun f =>
  eqv (sections b p f) (sections a p (along a j f)) (overPre a b j p f)
def shape (n : Nat) (d : Script → (Script → Script) → Script)
    (k : Script → Script → Script → Script → Script → Script) :=
  d (U n) fun a => d (U n) fun b => d (arr a b) fun j =>
  d (U n) fun t => d (arr t (U n)) (k a b j t)

def sumType (n : Nat) := shape n piT fun a b j t p =>
  arr (orth a b j t) (arr (relative a b j t p) (orth a b j (object t p)))

def constantSum (n : Nat) := lam (displaySumType n) fun w =>
  shape n lam fun a b j t p => lift w a b j t (lam b fun _ => p)
def constantSumType (n : Nat) := arr (displaySumType n) (sumType n)

theorem constantSumTyped : Every .empty (constantSum 0).read (constantSumType 0).read :=
  verified (t := constantSum 0) (a := constantSumType 0) 80 (by unfold derivable; decide +kernel)

def total := Expr.two .app (shift 0 (constantSum 0).read) displayTotal
theorem totalTyped (Γ : Env) : Judges Γ total (sumType 0).read := by
  have h : Judges Γ (shift 0 (constantSum 0).read)
      ((displaySumType 0).read.fn (sumType 0).read) := constantSumTyped.closed 0 Γ
  exact h.applyFn (displayTotalTyped Γ)

end Limits
end RSTT.FlatParameters.Derivation
