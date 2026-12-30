import FlatParameters.GlobalSquares
import FlatParameters.FixedHorn

namespace RSTT.FlatParameters.Derivation.Promotion.DiagramTest
open TT TT.Form TT.Induction Disjunction Horn Geometry Extension
set_option maxRecDepth 32000
set_option maxHeartbeats 9400000

def eqvProp := all (U 0) fun x => all (U 0) fun y => all (arr x y) fun f =>
  mere (isEquiv x y f)
def products := all (U 0) fun x => all (arr x (U 0)) fun p =>
  arr (all x fun z => mere (app p z)) (mere (all x (app p)))
def contractible := all (U 0) fun x => mere (contr x)
def prove := lam products fun pp => lam contractible fun cp =>
  lam (U 0) fun x => lam (U 0) fun y => lam (arr x y) fun f =>
    three pp y (lam y fun u => contr (Form.fiber x f u))
      (lam y fun u => app cp (Form.fiber x f u))
def proveType := arr products (arr contractible eqvProp)

def test (i b m v r h : Form) := lam (domain i) fun d =>
  lam (sideType i b d) (FixedHorn.cocartAt i b m v r h d)
def input (i b : Form) := all (domain i) fun d => arr (sideType i b d) (U 0)
def statement (i b t : Form) := all (domain i) fun d =>
  all (sideType i b d) fun f => mere (two t d f)
def atData (k : Form → Form → Form → Form → Form → Form → Form) :=
  all (U 0) fun i => all i fun b => all (op i) fun m =>
  all (lowerBound i b m) fun v => all (reflexive i m) fun r =>
  all (unique i m) (k i b m v r)
def give := lam (U 0) fun i => lam i fun b => lam (op i) fun m =>
  lam (lowerBound i b m) fun v => lam (reflexive i m) fun r =>
  lam (unique i m) (test i b m v r)
def giveType := atData fun i b _ _ _ _ => input i b
def onFixed := lam eqvProp fun p =>
  system lam fun i b m v r h d => lam (sideType i b d) fun f =>
    let w := edges (sideType i b d) (diagonalType i d) (sideAt i b d) (diagonalAt i b d)
    let z := pathSystem i m d
    let k := Geometry.restrict i b m v r h d
    three p (FixedHorn.source w z k f) (FixedHorn.target w f) (FixedHorn.rho w z k f)
def onFixedType := arr eqvProp (atData fun i b m v r h => statement i b (test i b m v r h))

theorem proveChecked : Every .empty (prove 0) (proveType 0) :=
  validate (by unfold accepts; decide +kernel)

theorem giveChecked : Every .empty (give 0) (giveType 0) :=
  validate (by unfold accepts; decide +kernel)

theorem onFixedChecked : Every .empty (onFixed 0) (onFixedType 0) :=
  validate (by unfold accepts; decide +kernel)



def proof := evaluate (prove 0) (GlobalChoice.keep 0) contractProof.read
theorem proofTyped (Γ : Env) : Judges Γ proof (eqvProp 0) := by
  have p := proveChecked.closed 0 Γ
  exact (p.app (GlobalChoice.keepTyped Γ 0)).app (contractTyped.closed 0 Γ)

def T := test I lo meet low same uniq
def mereOp := onTriangles (.two .app (onFixed 0) proof)
theorem mereTyped (Γ : Env) : Judges Γ mereOp (statement I lo T 0) := by
  have e := (onFixedChecked.closed 0 Γ).app (proofTyped Γ)
  exact (((((e.app (.basic .interval)).app (.basic .lo)).app (.basic .meet)).app
    (.basic .botLe)).app (.basic .leSelf)).app (.basic .orderUnique)

open Transpose (add)
def ctx :=
  let i := free 0
  let b := free 1
  let m := free 2
  let entries := [unique i m 5, reflexive i m 4, lowerBound i b m 3, op i 2, i 1, U 0 0]
  entries.foldr (fun x s => Scope.bind s x) Scope.empty
def raw := test (free 0) (free 1) (free 2) (free 3) (free 4) (free 5) 6
def declared := input (free 0) (free 1) 6
theorem openTest : Every ctx.env raw declared := by
  have h := ((check (colimits 100) ctx (embed raw) declared).get (by decide +kernel)).down
  rw [raw_embed] at h
  exact h

def values :=
  let f := add (add (add (fun _ => Expr.univ 0) (I 0)) (lo 0)) (meet 0)
  add (add (add f (low 0)) (same 0)) (uniq 0)
theorem assignment (Γ : Env) : SubOK ctx.env Γ values := by
  unfold ctx values
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact (.basic .orderUnique))
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact (.basic .leSelf))
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact (.basic .botLe))
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact (.basic .meet))
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact (.basic .lo))
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact (.basic .interval))
  intro k a ρ z
  cases z.1

theorem testTyped (Γ : Env) : Judges Γ (T 0) (input I lo 0) := by
  have h : Rises 0 ctx.env ctx.env := by
    iterate 6 apply Rises.snoc
    exact Rises.empty 0 _
  exact (openTest h).replace (assignment Γ)

end RSTT.FlatParameters.Derivation.Promotion.DiagramTest
