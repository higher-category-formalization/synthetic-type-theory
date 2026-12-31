import FlatParameters.AdjustedTransportConfigure
import FlatParameters.MarkedLineGraph

/-! Keep the chosen normalization paths for the bottom translation. -/
namespace RSTT.FlatParameters.Derivation.AdjustedTransport
open TT
open LICS.Mode
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

open TT.Form TT.Induction Disjunction
open RelativeGluing (arrow rows product slice specialize)
open GluingHorn (mapTo)
open Transport35.Square (horizontal diag)

namespace Open
open Triangle39 (coordinates joinPair joinPairTyped shapeSet)
open Triangle (shape shapeTyped)

def point (Γ : Env) := (stage Γ).bind (law 3)
def along := app (fun _ => test.wk 0) (free 3)
def term := Expr.bind .lam (law 3) (four along T beginAt hi endAt 4)
def input := arr law goal
variable (Γ : Env)
theorem low : Judges (point Γ) (beginAt 4) (eq T (app seg lo) 4) := by
  have t : Judges (point Γ) (T 4) (I 4) := (hT Γ).wk _
  have a := Triangle39.joinTyped (.basic .lo) t
  have b := Triangle39.joinTyped t (.basic .lo)
  have i := Judges.basic (g:=point Γ) .interval
  have e := i.reverse a t ((Relative.Lattice.joinBTyped _).app t)
  have c := i.concat t a b e (((Judges.basic .joinComm).app (.basic .lo)).app t)
  exact c.conv (.ident i t (((segTyped Γ).wk (law 3)).app (.basic .lo))) (.two (.refl _) (.symm .beta))
theorem high : Judges (point Γ) (endAt 4) (eq (app seg hi) hi 4) := by
  have t : Judges (point Γ) (T 4) (I 4) := (hT Γ).wk _
  have a := Triangle39.joinTyped t (.basic .hi)
  have b := Triangle39.joinTyped (.basic .hi) t
  have i := Judges.basic (g:=point Γ) .interval
  have c := i.concat a b (.basic .hi) (((Judges.basic .joinComm).app t).app (.basic .hi))
    ((Relative.Lattice.joinHTyped _).app t)
  exact c.conv (.ident i (((segTyped Γ).wk (law 3)).app (.basic .hi)) (.basic .hi))
    (.two (.symm .beta) (.refl _))

namespace Input
def i := free 0
def b := free 1
def e := free 2
def t := free 3
def a := free 4
def w := free 5
def r := free 6
def k := free 7
def sites := ([arr i i 7,arr i (arr i t) 6,Motion.lifts i b e t a 5,arrow t 4,
  U 0 3,i 2,i 1,U 0 0] : List Expr).foldr (fun y h => Scope.bind h y) Scope.empty
theorem sorted : Every sites.env (Path.law i b e a w r k 8) (.univ 0) :=
  MarkedRows.Variables.checkOpen (σ:=sites) (by unfold MarkedRows.Variables.valid; decide +kernel)
end Input
theorem lawTyped : Judges (stage Γ) (law 3) (.univ 0) := by
  have h := Input.sorted (Rises.snoc (Rises.snoc (Rises.snoc (Rises.snoc
    (Rises.snoc (Rises.snoc (Rises.snoc (Rises.snoc (Rises.empty 0 .empty) (U 0 0))
    (Input.i 1)) (Input.i 2)) (U 0 3)) (arrow Input.t 4))
    (Motion.lifts Input.i Input.b Input.e Input.t Input.a 5))
    (arr Input.i (arr Input.i Input.t) 6)) (arr Input.i Input.i 7))
  simp only [RelativeGluing.unshift] at h
  let q := Transpose.add
  let s := q (q (q (q (q (q (q (q (fun _ => .univ 0) (I 0)) (lo 0)) (hi 0))
    shape) (A 3)) (W 3)) (r 0)) (seg 3)
  have v : SubOK Input.sites.env (stage Γ) s := by
    unfold s q Input.sites
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (segTyped Γ)
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (rTyped _)
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (hW Γ)
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (hA Γ)
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (shapeTyped _)
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (.basic .hi)
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (.basic .lo)
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (.basic .interval)
    intro i t ρ k
    cases k.1
  exact h.replace v

theorem typed : Judges (stage Γ) term (input 3) := by
  have t : Judges (point Γ) (T 4) (I 4) := (hT Γ).wk _
  have e : Judges (point Γ) (along 4) (ready 4) :=
    ((testTyped Γ).wk (law 3)).app .here
  exact .lam (lawTyped Γ) ((((e.app t).app (low Γ)).app (.basic .hi)).app (high Γ))
end Open
end RSTT.FlatParameters.Derivation.AdjustedTransport
