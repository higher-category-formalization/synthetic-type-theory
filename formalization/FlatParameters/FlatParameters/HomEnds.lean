import FlatParameters.HomSquare
import FlatParameters.HomEndpoints
import FlatParameters.HornOpen

/-! Specialize the square argument to the actual interval with arbitrary
parameters, leaving the two endpoint proofs in the hom type. -/
namespace RSTT.FlatParameters.Derivation.HomLocality
open TT
set_option maxRecDepth 36000
set_option maxHeartbeats 6400000
set_option pp.maxSteps 3000

def ends (x : Expr) := Expr.bind .pi x.power
  (.two .ident (.two .app (.var 0) (.basic .lo)) (.two .app (.var 0) (.basic .hi)))
def codes (t : Expr) := Expr.bind .pi t (.bind .pi (t.wk 0)
  (Grid.code (Form.eq (Form.free 0) (Form.free 1)) 2))
theorem sub_ends (σ : Sub) (x : Expr) : sub σ (ends x) = ends (sub σ x) := by
  rw [ends,sub,Expr.power,sub_fn]
  rfl
theorem sub_codes (σ : Sub) (t : Expr) : sub σ (codes t) = codes (sub σ t) := by
  rw [codes,sub,sub,sub_wk]
  rfl

namespace Square
open HomEndpoints (separate sub_separate)

def last (t a : Expr) :=
  Expr.bind .pi t (ends (separate (t.wk 0) (a.wk 0) (.var 0)))
def request (t : Expr) :=
  (codes t).fn ((Horn.segalType t).fn (.bind .pi t (last (t.wk 0) (.var 0))))

theorem sub_last (σ : Sub) (t a : Expr) :
    sub σ (last t a) = last (sub σ t) (sub σ a) := by
  simp only [last,sub,sub_ends,sub_separate,sub_wk]; rfl
theorem sub_request (σ : Sub) (t : Expr) :
    sub σ (request t) = request (sub σ t) := by
  simp only [request,sub_fn,sub_codes,Horn.sub_segalType,sub,sub_last,sub_wk]; rfl

def givenInterval (n : Nat) := Expr.two .app (Horn.intervalArgs (moveOp n)) (.basic .leSelf)
theorem givenIntervalTyped (Γ : Env) (n : Nat) (hn : n = 0 ∨ n = 1) :
    Judges Γ (givenInterval n) (.bind .pi (.univ n) (request (.var 0))) :=
  ((((((moveTyped Γ n hn).app (.basic .interval)).app (.basic .lo)).app
    (.basic .hi)).app (.basic .meet)).app (.basic .intervalSet)).app (.basic .leSelf)

def endsOp (n : Nat) (t c s a b : Expr) :=
  evaluate (.two .app (evaluate (givenInterval n) t c) s) a b
theorem endsTyped {Γ : Env} {n : Nat} {t c s a b : Expr} (hn : n = 0 ∨ n = 1)
    (ht : Judges Γ t (.univ n)) (hc : Judges Γ c (codes t))
    (hs : Judges Γ s (Horn.segalType t)) (ha : Judges Γ a t) (hb : Judges Γ b t) :
    Judges Γ (endsOp n t c s a b) (ends (separate t a b)) := by
  have p := (givenIntervalTyped Γ n hn).app ht
  rw [← sub_replace,sub_request] at p
  change Judges Γ _ (request t) at p
  have q := ((p.applyFn hc).applyFn hs).app ha
  rw [← sub_replace,sub_last,sub_replace,Expr.sub_wk] at q
  change Judges Γ _ (last t a) at q
  have r := q.app hb
  rw [← sub_replace,sub_ends,sub_separate] at r
  simp only [sub_replace,Expr.sub_wk] at r
  exact r

end Square
end RSTT.FlatParameters.Derivation.HomLocality
