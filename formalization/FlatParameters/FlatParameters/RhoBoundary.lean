import FlatParameters.RhoSpecialize

/-! A boundary over a base triangle maps to the pullback by taking the displayed horn and the reflexive path. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Pullback
namespace Standard
open Squares (A X stage)
open Family (whole arrows boundary)

def toPullback (n : Nat) := lam boundary fun z =>
  let f := fst z
  let b := app res f
  let y := two (correspondence n) f (snd z)
  pair target f (pair (Form.fiber displayedTotal forget b)
    (pair displayedTotal b y) (refl b))
def equivalence (n : Nat) := isEquiv boundary target (toPullback n)
def proof (n : Nat) :=
  let a := evaluate (evaluate (assembledProof n) (Family.triangles 5) (base 5))
    (displayed 5) (res 5)
  Expr.two .app (evaluate a (Family.Q 5) (correspondence n 5)) (specialized n)

variable (Γ : Env) (n : Nat)
variable (b : Judges (stage Γ n) (base 5) (.univ n))
variable (d : Judges (stage Γ n) (displayed 5) (arr base (U 0) 5))
variable (r : Judges (stage Γ n) (res 5) (arr Family.triangles base 5))
include b d r

theorem targetTyped : Judges (stage Γ n) (target 5) (.univ n) := by
  let t := Family.triangles 5
  have h := (r.wk t).app (Triangular.feature Γ n)
  have p : Judges (stage Γ n) (displayed 5) ((base 5).fn (.univ 0)) := d
  have z := Judges.sigma (Triangular.inputTyped Γ n)
    (Display.overTyped (b.wk t) (p.wkFn t) h)
  simp only [Nat.max_zero,Nat.max_self] at z
  exact z

theorem toPullbackTyped
    (c : Judges (stage Γ n) (correspondence n 5) (matchingType 5)) :
    Judges (stage Γ n) (toPullback n 5) (arr boundary target 5) := by
  let t := boundary 5
  have p : Judges (stage Γ n) (displayed 5) ((base 5).fn (.univ 0)) := d
  have f := (Family.zTyped Γ n).fst
  have h := (r.wk t).app f
  have q := (p.wkFn t).applyFn h
  have y := (((c.wk t).app f).app (Family.zTyped Γ n).snd).conv q .beta
  have u := Display.embedTyped (b.wk t) (p.wkFn t) h y
  exact .lam (Family.boundaryTyped Γ n)
    (.pack ((targetTyped Γ n b d r).wk t) f u)

theorem compareTyped (hn : n = 0 ∨ n = 1)
    (u : Judges (stage Γ n) (assembledProof n) (assembled n).read)
    (c : Judges (stage Γ n) (correspondence n 5) (matchingType 5))
    (v : Judges (stage Γ n) (specialized n) (aligned n 5)) :
    Judges (stage Γ n) (proof n) (equivalence n 5) := by
  have t := (((u.app (Triangular.inputTyped Γ n)).app b).app d).app r
  have p := (t.app (Family.qTyped Γ n)).app c
  refine Literal.castType (p.app v) ?_
  rcases hn with rfl|rfl <;> decide +kernel

end Standard

end Pullback
end RSTT.FlatParameters.Derivation.Promotion.Rho
