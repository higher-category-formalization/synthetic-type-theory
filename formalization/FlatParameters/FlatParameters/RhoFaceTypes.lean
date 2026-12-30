import FlatParameters.RhoFaces

/-! Formation and restriction for a diagram which depends on the order witnesses. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Faces
open Triangular (diagram prescribed D)
open Transpose (add)
def a := free 0
def b := free 1
def m := free 2
def v := free 3
def r := free 4
def d := free 5
def q := free 6
def c := free 7
def entries :=
  [Triangular.corner b m v r d 7, Triangular.labels a b v d 6, Triangular.diagrams a m 5,
    reflexive a m 4, lowerBound a b m 3, op a 2, a 1, U 0 0]
def scope := entries.foldr (fun x s => Scope.bind s x) Scope.empty
def args :=
  let w := add (add (add (fun _ => .univ 0) (I 0)) (lo 0)) (meet 0)
  let x := add (add (add w (low 0)) (Promotion.same 0)) (D 1)
  add (add x (Triangular.localSide D 1)) (prescribed D 1)
theorem assignment (Γ : Env) : SubOK scope.env (Γ.bind (diagram 0)) args := by
  let Δ := Γ.bind (diagram 0)
  have y : Judges Δ (D 1) (diagram 0) := Judges.here
  have e : Judges Δ (prescribed D 1) (Triangular.corner lo meet low Promotion.same D 1) :=
    (Triangular.marksTyped Δ).app y
  unfold scope entries args
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact e)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact Triangular.localTyped Γ)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact y)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact .basic .leSelf)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact .basic .botLe)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact .basic .meet)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact .basic .lo)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact .basic .interval)
  intro k t ρ z
  cases z.1

theorem recognize {x t : Expr} (Γ : Env)
    (e : (check (colimits 110) scope (embed x) t).isSome) :
    Judges (Γ.bind (diagram 0)) (sub args x) (sub args t) := by
  have h := ((check (colimits 110) scope (embed x) t).get e).down
  rw [raw_embed] at h
  have k : Rises 0 scope.env scope.env := by
    iterate 8 apply Rises.snoc
    exact Rises.empty 0 _
  have z := h k
  have hz : Judges scope.env x t := by
    have shiftZero (u : Expr) : shift 0 u = u := by
      induction u with
      | two o x y ih jh => cases o <;> simp [shift,opAt,ih,jh]
      | _ => simp_all [shift]
    rw [shiftZero,shiftZero] at z
    exact z
  exact hz.replace (assignment Γ)

def T (e : Form) := Triangular.sections I meet e
def B (e : Form) := rim I lo low Promotion.same e (prescribed e)
def R (e : Form) := res I lo meet low Promotion.same e (prescribed e)
def visibleAt (e : Form) := visible I lo meet low Promotion.same e (Triangular.localSide e) (prescribed e)

theorem tTyped (Γ : Env) : Judges (Γ.bind (diagram 0)) (T D 1) (.univ 0) :=
  recognize (x:=Triangular.sections a m d 8) (t:=.univ 0) Γ (by decide +kernel)
theorem bTyped (Γ : Env) : Judges (Γ.bind (diagram 0)) (B D 1) (.univ 0) :=
  recognize (x:=rim a b v r d c 8) (t:=.univ 0) Γ (by decide +kernel)
theorem rTyped (Γ : Env) : Judges (Γ.bind (diagram 0)) (R D 1) (arr (T D) (B D) 1) :=
  recognize (x:=res a b m v r d c 8)
    (t:=arr (Triangular.sections a m d) (rim a b v r d c) 8) Γ (by decide +kernel)
theorem visibleTyped (Γ : Env) : Judges (Γ.bind (diagram 0)) (visibleAt D 1) (.univ 0) :=
  recognize (x:=visible a b m v r d q c 8) (t:=.univ 0) Γ (by decide +kernel)

end Faces
end RSTT.FlatParameters.Derivation.Promotion.Rho
