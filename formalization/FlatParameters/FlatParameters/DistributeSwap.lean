import FlatParameters.Distribute

/-! Exchange of two independent arguments under either dependent sum or
dependent product. The dependent payload may mention both arguments. -/
namespace RSTT.FlatParameters.Derivation.Distribute
open TT
set_option maxRecDepth 31000
set_option maxHeartbeats 6800000

namespace Switch
open Script
def swap (x y : Script) (d : Script → Script → Script) :=
  let a := sig x fun i => sig y (d i)
  let b := sig y fun j => sig x fun i => d i j
  lam a fun z => pair b (fst (snd z)) (pair (sig x fun i => d i (fst (snd z))) (fst z) (snd (snd z)))
def twice (x y : Script) (d : Script → Script → Script) :=
  let row := fun i => sig y (d i)
  let a := sig x row
  let f := swap x y d
  let g := swap y x fun j i => d i j
  let m := fun z => path (app g (app f z)) z
  lam a fun z => split z (lam a m) (lam x fun i => lam (row i) fun w =>
    split w (lam (row i) fun q => m (pair a i q))
      (lam y fun j => lam (d i j) fun e => refl (pair a i (pair (row i) j e))))
def body := lam (qinvType 0) fun qi =>
  lam (U 0) fun x => lam (U 0) fun y => lam (arr x (arr y (U 0))) fun d =>
    let v := fun i j => app (app d i) j
    let w := fun j i => v i j
    let a := sig x fun i => sig y (v i)
    let b := sig y fun j => sig x (w j)
    let f := swap x y v
    let g := swap y x w
    let q := app (app (app (app (app (app qi a) b) f) g) (twice x y v)) (twice y x w)
    fst (fst (app (ua a b) (pair (equiv a b) f q)))
def rule := piT (U 0) fun x => piT (U 0) fun y => piT (arr x (arr y (U 0))) fun d =>
  path (sig x fun i => sig y fun j => app (app d i) j)
       (sig y fun j => sig x fun i => app (app d i) j)
def args := arr (qinvType 0) rule
theorem swapChecked : Every .empty body.read args.read :=
  verified (t:=body) (a:=args) 105 (by unfold derivable; decide +kernel)

end Switch

open TT.Form TT.Induction Disjunction
def exchange (bind : Disjunction.Binder) :=
  all (U 0) fun x => all (U 0) fun y => all (arr x (arr y (U 0))) fun d =>
    eq (bind x fun i => bind y fun j => two d i j) (bind y fun j => bind x fun i => two d i j)
def swapOp := Expr.two .app Switch.body.read (qinvRule 0).read
theorem swapTyped (Γ : Env) : Judges Γ swapOp (exchange Form.sum 0) := by
  have h : Judges Γ Switch.body.read Switch.args.read := Switch.swapChecked.closed 0 Γ
  exact h.app (qinv Γ 0)

def reverseBody := lam byEquiv fun ua => lam GluingHorn.qi fun qi => lam GluingHorn.fe fun ext =>
  lam (U 0) fun x => lam (U 0) fun y => lam (arr x (arr y (U 0))) fun d =>
    let a := all x fun i => all y fun j => two d i j
    let b := all y fun j => all x fun i => two d i j
    let f := lam a fun u => lam y fun j => lam x fun i => two u i j
    let g := lam b fun u => lam x fun i => lam y fun j => two u j i
    let p := lam a fun u => five ext x (lam x fun i => all y fun j => two d i j)
      (lam x fun i => lam y fun j => two u i j) u (lam x fun i => unary .eta (app u i))
    let q := lam b fun u => five ext y (lam y fun j => all x fun i => two d i j)
      (lam y fun j => lam x fun i => two u j i) u (lam y fun j => unary .eta (app u j))
    four ua a b f (six qi a b f g p q)
def reverseArgs := arr byEquiv (arr GluingHorn.qi (arr GluingHorn.fe (exchange all)))
theorem reverseChecked : Every .empty (reverseBody 0) (reverseArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def reverseOp := Expr.two .app (evaluate (reverseBody 0) (asType 0) (qinvRule 0).read) extProof.read
theorem reverseTyped (Γ : Env) : Judges Γ reverseOp (exchange all 0) := by
  have h : Judges Γ (.two .app (reverseBody 0) (asType 0)) (arr GluingHorn.qi (arr GluingHorn.fe (exchange all)) 0) :=
    (reverseChecked.app byEquivReady).closed 0 Γ
  have t : Judges Γ extProof.read (GluingHorn.fe 0) := GluingHorn.feTyped.closed 0 Γ
  exact (h.app (qinv Γ 0)).app t

end RSTT.FlatParameters.Derivation.Distribute
