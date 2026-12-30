import FlatParameters.RhoOverHorn

/-! The outer horn in the base, the displayed section type, and restriction of base triangles. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Pullback
namespace Standard
open Squares (A X stage)
open Family (whole arrows boundary)

def frame : Frame := ⟨I,lo,meet,low,Promotion.same,uniq⟩
def base := frame.baseHorn X
def res := frame.restriction X
def displayed := frame.display X A
def inBase := frame.input Triangular.compareTerm X A
def outBase := frame.output X A
def displayedTotal := Family.sumSpace base displayed
def forget := lam displayedTotal fst
def target := Form.sum Family.triangles fun f =>
  Form.fiber displayedTotal forget (app res f)

theorem inputBeta : Conv (inBase 5) (Family.Q 5) :=
  ((conversion _ _ 105).get (by decide +kernel)).down

def correspondence (n : Nat) := frame.matchAt Triangular.compareTerm (turnOp n) X A
def oldToNew (d : Frame) (k x a : Form) :=
  all (d.carrier x) fun f => arr (d.old k a f) (d.updated x a f)

namespace Variables
def i := free 0
def b := free 1
def m := free 2
def v := free 3
def r := free 4
def h := free 5
def k := free 6
def j := free 7
def x := free 8
def a := free 9
def d : Frame := ⟨i,b,m,v,r,h⟩
def scope (n : Nat) := ([arr x (U 0) 9, U n 8, turnType n k 7, Triangular.compareType 6,
  unique i m 5, reflexive i m 4, lowerBound i b m 3, Geometry.op i 2, i 1, U 0 0] :
  List Expr).foldr (fun y s => Scope.bind s y) Scope.empty
open Transpose (add)
def args (n : Nat) :=
  let w := add (add (add (fun _ => .univ 0) (I 0)) (lo 0)) (meet 0)
  let y := add (add (add w (low 0)) (Promotion.same 0)) (uniq 0)
  let z := add (add y (Triangular.compareTerm 0)) (turnOp n 0)
  add (add z (X 5)) (A 5)
theorem assignment (Γ : Env) (n : Nat)
    (e : Judges (stage Γ n) (turnOp n 0) (turnType n Triangular.compareTerm 0)) :
    SubOK (scope n).env (stage Γ n) (args n) := by
  unfold scope args
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact Family.aTyped Γ n)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact Family.xTyped Γ n)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact e)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact Triangular.compareChecked.closed 0 _)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact .basic .orderUnique)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact .basic .leSelf)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact .basic .botLe)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact .basic .meet)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact .basic .lo)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact .basic .interval)
  intro k t ρ w
  cases w.1

theorem checkAfter {u t : Expr} (σ : Scope) {Δ : Env} {ρ : Sub}
    (s : SubOK σ.env Δ ρ) (v : (check (colimits 115) σ (embed u) t).isSome) :
    Judges Δ (sub ρ u) (sub ρ t) := by
  have z := ((check (colimits 115) σ (embed u) t).get v).down
  rw [raw_embed] at z
  have shiftZero (u : Expr) : shift 0 u = u := by
    induction u with
    | two o x y ih jh => cases o <;> simp [shift,opAt,ih,jh]
    | _ => simp_all [shift]
  have p : Rises 0 σ.env σ.env := by
    intro k μ t h
    rw [shiftZero]
    exact h
  have r := z p
  rw [shiftZero,shiftZero] at r
  exact r.replace s

theorem useAt {u t : Expr} (Γ : Env) (n : Nat)
    (e : Judges (stage Γ n) (turnOp n 0) (turnType n Triangular.compareTerm 0))
    (v : (check (colimits 115) (scope n) (embed u) t).isSome) :
    Judges (stage Γ n) (sub (args n) u) (sub (args n) t) :=
  checkAfter (scope n) (assignment Γ n e) v

theorem baseTyped0 (Γ : Env) : Judges (stage Γ 0) (base 5) (U 0 5) :=
  useAt (u:=d.baseHorn x 10) (t:=U 0 10) Γ 0 (turnReady0.closed 0 _) (by decide +kernel)

theorem resTyped0 (Γ : Env) : Judges (stage Γ 0) (res 5) (arr Family.triangles base 5) :=
  useAt (u:=d.restriction x 10) (t:=arr (d.carrier x) (d.baseHorn x) 10) Γ 0 (turnReady0.closed 0 _) (by decide +kernel)

theorem displayTyped0 (Γ : Env) : Judges (stage Γ 0) (displayed 5) (arr base (U 0) 5) :=
  useAt (u:=d.display x a 10) (t:=arr (d.baseHorn x) (U 0) 10) Γ 0 (turnReady0.closed 0 _) (by decide +kernel)

theorem baseTyped1 (Γ : Env) : Judges (stage Γ 1) (base 5) (U 1 5) :=
  useAt (u:=d.baseHorn x 10) (t:=U 1 10) Γ 1 (turnReady1.closed 0 _) (by decide +kernel)

theorem resTyped1 (Γ : Env) : Judges (stage Γ 1) (res 5) (arr Family.triangles base 5) :=
  useAt (u:=d.restriction x 10) (t:=arr (d.carrier x) (d.baseHorn x) 10) Γ 1 (turnReady1.closed 0 _) (by decide +kernel)

theorem displayTyped1 (Γ : Env) : Judges (stage Γ 1) (displayed 5) (arr base (U 0) 5) :=
  useAt (u:=d.display x a 10) (t:=arr (d.baseHorn x) (U 0) 10) Γ 1 (turnReady1.closed 0 _) (by decide +kernel)

end Variables

end Standard

end Pullback
end RSTT.FlatParameters.Derivation.Promotion.Rho
