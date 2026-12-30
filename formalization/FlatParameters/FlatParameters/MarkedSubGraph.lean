import FlatParameters.MarkedLineGraph

/-! Assign the linewise rule, graph and selected lifts to the open telescope. -/
namespace RSTT.FlatParameters.Derivation.MarkedRows
open TT TT.Form TT.Induction Disjunction
open GlueLift (atLines decoratedOn projections ordinate bindTests markMap)
open RelativeGluing (atEach graph product family glued)
open GluingHorn (mapTo)
set_option maxRecDepth 32000
set_option maxHeartbeats 5900000

open Transpose (add)
open RelativeGluing (Map Product Glue Tests productTyped glueTyped)
open GlueLift (Selected Preserves)
open Promotion.DiagramTest (P pTyped)

def feeds (l op x f g h sf sg z : Expr) :=
  let a := add (add (fun _ => .univ 0) (I 0)) (lo 0)
  let b := add (add a (P 0)) Categories.simplicial
  let c := add (add b l) op
  let d := add (add (add (add c x) f) g) h
  add (add (add d sf) sg) z

theorem fromOpen {u t : Expr} {σ : Scope} {Δ : Env} {ρ : Sub}
    (s : SubOK σ.env Δ ρ) (z : Every σ.env u t) : Judges Δ (sub ρ u) (sub ρ t) := by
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


theorem subAgree (s t : Sub) (x : Expr) (k : Nat) (h : Expr.inScope k x)
    (d : ∀ i, i < k → s i = t i) : sub s x = sub t x := by
  induction x generalizing k s t <;> simp only [Expr.inScope, Bool.and_eq_true, decide_eq_true_eq] at h
  case var => exact d _ h
  case bind ih ih' =>
    rw [sub,sub,ih _ _ _ h.1 d,ih' _ _ _ h.2]
    intro i l
    cases i with
    | zero => rfl
    | succ m => rw [FlatParameters.lift,FlatParameters.lift,d m (Nat.lt_of_succ_lt_succ l)]
  case one ih => rw [sub,sub,ih _ _ _ h d]
  case two ih ih' => rw [sub,sub,ih _ _ _ h.1 d,ih' _ _ _ h.2 d]
  case pack i j l => rw [sub,sub,i _ _ _ h.1.1 d,j _ _ _ h.1.2 d,l _ _ _ h.2 d]
  all_goals rfl

def fourArgs (x f g h : Expr) : Sub := add (add (add (add (fun _ => .univ 0) x) f) g) h

theorem substituteGraph (x f g h t : Expr) (ht : t.inScope 4) :
    sub (GlueLift.atFamily x f g h) t = sub (fourArgs x f g h) t := by
  apply subAgree _ _ _ 4 ht
  intro i hi
  match i with
  | 0 => exact GlueLift.atMap _ _ _ _
  | 1 => exact GlueLift.atTarget _ _ _ _
  | 2 => exact GlueLift.atSource _ _ _ _
  | 3 => exact GlueLift.atBase _ _ _ _
  | n+4 => omega

end RSTT.FlatParameters.Derivation.MarkedRows
