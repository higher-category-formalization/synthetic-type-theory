import FlatParameters.Conversion
import FlatParameters.Contexts

/-! The canonical map of Axiom 1 and its computation at reflexivity.
The inverse to the identity has a specified contraction by J and Σ elimination. -/
namespace RSTT.FlatParameters
open TT

def splitType (a b m : Expr) :=
  let s := Expr.bind .sigma a b
  Expr.bind .pi a (.bind .pi b (.two .app ((m.wk 0).wk 0)
    (.pack ((s.wk 0).wk 0) (.var 1) (.var 0))))

theorem ren_splitType (r : Ren) (a b m : Expr) :
    rename r (splitType a b m) = splitType (rename r a) (rename (up r) b) (rename r m) := by
  simp only [splitType,rename,ren_wk]; rfl

theorem sub_splitType (s : Sub) (a b m : Expr) :
    sub s (splitType a b m) = splitType (sub s a) (sub (lift s) b) (sub s m) := by
  simp only [splitType,sub,sub_wk]; rfl

namespace Canonical
open TT.Form
def ident (a : Form) := lam a id
def atId (a y : Form) := Form.fiber a (ident a) y
def atCenter (a y : Form) := pair (atId a y) y (unary .refl y)
def pointTo (a x y p : Form) :=
  eq (atCenter a y) (pair (atId a y) x p)

def identityProof (i : Nat) (a : Form) :=
  lam a fun y =>
    pair (contr (atId a y)) (atCenter a y)
      (lam (atId a y) fun z =>
        binary .split z (lam a fun x => lam (eq (app (ident a) x) y) fun p =>
          app₂ (app₂ (binary (.ind i) a x)
            (lam a fun u => lam (eq x u) fun q => pointTo a x u q)
            (unary .refl (atCenter a x))) y p))

def equiv (a b : Form) := sum (arr a b) (isEquiv a b)

def canonicalMap (i : Nat) :=
  lam (U i) fun a => lam (U i) fun b =>
    app (app₂ (binary (.ind i) (U i) a)
      (lam (U i) fun c => lam (eq a c) fun _ => equiv a c)
      (pair (equiv a a) (ident a) (identityProof i a))) b
end Canonical

def equivType (a b : Expr) :=
  Expr.bind .sigma (a.fn b) (invertible (a.wk 0) (b.wk 0) (.var 0))
def idToEquiv (i : Nat) (a b : Expr) := evaluate (Canonical.canonicalMap i 0) a b
def axiom1 (i : Nat) (a b : Expr) :=
  invertible (.two .ident a b) (equivType a b) (idToEquiv i a b)

theorem ren_idToEquiv (r : Ren) (i : Nat) (a b : Expr) :
    rename r (idToEquiv i a b) = idToEquiv i (rename r a) (rename r b) := rfl

theorem sub_idToEquiv (s : Sub) (i : Nat) (a b : Expr) :
    sub s (idToEquiv i a b) = idToEquiv i (sub s a) (sub s b) := rfl

theorem ren_equivType (r : Ren) (a b : Expr) :
    rename r (equivType a b) = equivType (rename r a) (rename r b) := by
  simp only [equivType,invertible,contraction,rename,ren_wk,ren_fn,ren_fiber]
  rfl

theorem sub_equivType (s : Sub) (a b : Expr) :
    sub s (equivType a b) = equivType (sub s a) (sub s b) := by
  simp only [equivType,invertible,contraction,sub,sub_wk,sub_fn,sub_fiber]
  rfl

theorem ren_ax1 (r : Ren) (i : Nat) (a b : Expr) :
    rename r (axiom1 i a b) = axiom1 i (rename r a) (rename r b) := by
  simp only [axiom1,equivType,idToEquiv,evaluate,invertible,contraction,rename,ren_wk,ren_fn,ren_fiber]
  rfl

theorem sub_ax1 (s : Sub) (i : Nat) (a b : Expr) :
    sub s (axiom1 i a b) = axiom1 i (sub s a) (sub s b) := by
  simp only [axiom1,equivType,idToEquiv,evaluate,invertible,contraction,sub,sub_wk,sub_fn,sub_fiber]
  rfl

end RSTT.FlatParameters
