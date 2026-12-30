import FlatParameters.Contexts

/-! MTT elimination under plain or flat and the canonical map of
Axiom 3. The latter is a term assembled from J and elimination. -/
namespace RSTT.FlatParameters
open TT LICS.Mode

/-- Replace the newest variable by the introduction of its namesake
in the flat branch. All older variables keep their positions. -/
def boxTop : Sub
  | 0 => .one .introFlat (.var 0)
  | i+1 => .var (i+1)

def branch (b : Expr) := sub boxTop b

theorem branch_wk (b : Expr) : branch (b.wk 0) = b.wk 0 := by
  rw [branch, ← rename_succ, ren_sub]
  change sub (Expr.var ∘ Nat.succ) b = _
  rw [← ren_sub, sub_id]

theorem ren_branch (r : Ren) (b : Expr) :
    rename (up r) (branch b) = branch (rename (up r) b) := by
  rw [branch, branch, sub_ren, ren_sub]
  exact congrArg (fun z => sub z b) (funext fun i => by cases i <;> rfl)

theorem sub_branch (s : Sub) (b : Expr) :
    sub (lift s) (branch b) = branch (sub (lift s) b) := by
  rw [branch, branch, sub_sub, sub_sub]
  apply congrArg (fun z => sub z b)
  funext i
  cases i with
  | zero => rfl
  | succ i => exact (branch_wk (s i)).symm

theorem branch_inst (b x : Expr) :
    Expr.subst 0 x (branch b) = Expr.subst 0 (.one .introFlat x) b := by
  rw [branch, ← sub_replace, ← sub_replace, sub_sub]
  exact congrArg (fun z => sub z b) (funext fun i => by cases i <;> rfl)

/-- Code for the identity type at a point of ♭A. -/
def code (x z : Expr) := Expr.bind .letFlat z
  (.one .flat (.two .ident (x.wk 0) (.var 0)))

def codeMotive (a x : Expr) := Expr.bind .lam (.one .flat a)
  (.bind .lam (.two .ident (.one .introFlat (x.wk 0)) (.var 0))
    ((code (x.wk 0) (.var 0)).wk 0))

def pathMap (i : Nat) (a x y : Expr) := Expr.two .app
  (.two .app (.two .app (.two (.ind i) (.one .flat a) (.one .introFlat x))
    (codeMotive a x)) (.one .introFlat (.one .refl x))) (.one .introFlat y)

def pathSource (x y : Expr) := Expr.two .ident (.one .introFlat x) (.one .introFlat y)
def pathTarget (x y : Expr) := Expr.one .flat (.two .ident x y)
def axiom3 (i : Nat) (a x y : Expr) := invertible (pathSource x y) (pathTarget x y) (pathMap i a x y)

theorem ren_pathMap (r : Ren) (i : Nat) (a x y : Expr) :
    rename r (pathMap i a x y) = pathMap i (rename r a) (rename r x) (rename r y) := by
  simp only [pathMap, codeMotive, code, rename, ren_wk]; rfl

theorem sub_pathMap (s : Sub) (i : Nat) (a x y : Expr) :
    sub s (pathMap i a x y) = pathMap i (sub s a) (sub s x) (sub s y) := by
  simp only [pathMap, codeMotive, code, sub, sub_wk]; rfl

theorem ren_ax3 (r : Ren) (i : Nat) (a x y : Expr) :
    rename r (axiom3 i a x y) = axiom3 i (rename r a) (rename r x) (rename r y) := by
  simp only [axiom3, pathSource, pathTarget, invertible, contraction, rename, ren_wk,
    ren_fiber, ren_pathMap]; rfl

theorem sub_ax3 (s : Sub) (i : Nat) (a x y : Expr) :
    sub s (axiom3 i a x y) = axiom3 i (sub s a) (sub s x) (sub s y) := by
  simp only [axiom3, pathSource, pathTarget, invertible, contraction, sub, sub_wk,
    sub_fiber, sub_pathMap]; rfl

end RSTT.FlatParameters
