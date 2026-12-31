import FlatParameters.HomDiagonalTrace

/-! The comparison on the diagonal computes to the two prescribed
paths, including when the paths themselves have higher structure. -/
namespace RSTT.FlatParameters.Derivation.HomLocality
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 36000
set_option maxHeartbeats 6400000
set_option pp.maxSteps 3000
namespace Diagonal
open Horn (tri shape atPoint)
open Relative (bounded cut)
def diagonalAt (i m v h : Form) := lam i fun j =>
  app (fst h) (Horn.atPoint i m j j (app v j))
def position (i b e m v j u : Form) :=
  pair (shape i b e m) (Horn.atPoint i m j j (app v j)) u
def atVertex (n : Nat) (i b e m v f g c h j u y p : Form) :=
  let z := position i b e m v j u
  chain n (eq (two f j j) (two g j j)) (app (diagonalAt i m v h) j)
    (three (fst c) j j u) y (app (snd h) z) p

def read (n : Nat) := lam (introType 0) fun ins =>
  frames n lam fun i b e m _ v _ _ _ f g l r _ =>
  lam (bounded i b e (diff i f g) l r) fun c => lam (extension i b e m f g c) fun h =>
    let u := app (snd (two ins (eq b e) (eq b b))) (refl b)
    let w := app (fst (two ins (eq e e) (eq e b))) (refl e)
    let d := diagonalAt i m v h
    let get := atVertex n i b e m v f g c h
    let zero := get b u (app l b) (two (fst (snd c)) b u)
    let one := get e w (app r e) (two (snd (snd c)) e w)
    pair (solution i b e f g l r) d (pair (agreement b e l r d) zero one)
def readType (n : Nat) := frames n all fun i b e m _ _ _ _ _ f g l r _ =>
  all (bounded i b e (diff i f g) l r) fun c =>
  arr (extension i b e m f g c) (solution i b e f g l r)
def readArgs (n : Nat) := arr (introType 0) (readType n)
theorem readChecked0 : Every .empty (read 0 0) (readArgs 0 0) :=
  validate (by unfold accepts; decide +kernel)
theorem readChecked1 : Every .empty (read 1 0) (readArgs 1 0) :=
  validate (by unfold accepts; decide +kernel)

def goal (n : Nat) := frames n all fun i b e _ _ _ _ _ _ f g l r _ =>
  solution i b e f g l r
def body (n : Nat) := lam (onCut n) fun patch => lam (onTriangle n) fun extend =>
  lam (readType n) fun use =>
  frames n lam fun i b e m s v t codes seg f g l r p =>
    let apply := fun h => two (six (six h i b e m s v) t codes seg f g l) r p
    let c := apply patch
    two (apply use) c (app (apply extend) c)
def inputs (n : Nat) := arr (onCut n) (arr (onTriangle n) (arr (readType n) (goal n)))
theorem bodyChecked0 : Every .empty (body 0 0) (inputs 0 0) :=
  validate (by unfold accepts; decide +kernel)
theorem bodyChecked1 : Every .empty (body 1 0) (inputs 1 0) :=
  validate (by unfold accepts; decide +kernel)

def readOp (n : Nat) := Expr.two .app (read n 0) (introOp 0)
def op (n : Nat) := Expr.two .app (evaluate (body n 0) (cutOp n) (triOp n)) (readOp n)
theorem readTyped (Γ : Env) (n : Nat) (hn : n = 0 ∨ n = 1) :
    Judges Γ (readOp n) (readType n 0) := by
  have h : Judges Γ (read n 0) (readArgs n 0) := by
    rcases hn with rfl | rfl
    · exact readChecked0.closed 0 Γ
    · exact readChecked1.closed 0 Γ
  exact h.app (introTyped Γ 0)
theorem typed (Γ : Env) (n : Nat) (hn : n = 0 ∨ n = 1) : Judges Γ (op n) (goal n 0) := by
  have h : Judges Γ (body n 0) (inputs n 0) := by
    rcases hn with rfl | rfl
    · exact bodyChecked0.closed 0 Γ
    · exact bodyChecked1.closed 0 Γ
  exact ((h.app (cutTyped Γ n hn)).app (triTyped Γ n hn)).app (readTyped Γ n hn)

end Diagonal
end RSTT.FlatParameters.Derivation.HomLocality
