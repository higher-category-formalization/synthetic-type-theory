import FlatParameters.Glue36Rows

/-! Instantiate the row comparison at the primitive interval and its actual marking. Locality is used only for the decorated-edge criterion. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (rows arrow product familyMap)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 32000
set_option maxHeartbeats 2300000
set_option pp.maxSteps 1200

namespace Family
open GluingHorn.LocalCut (localUnary)
open GluingHorn (simpleCode)
def raw (n : Nat) :=
  evaluate (evaluate (evaluate (Derivation.shift 0 (op n)) (I 0) (lo 0))
    (hi 0) (.basic .intervalSet)) (P 0) Categories.simplicial
def target (x a f g c r : Form) :=
  arr (RelativeGluing.atEach (product x I) simpleCode a)
    (arr (Initial.normal I lo x a r)
      (arr (through I lo x a f g r)
        (arr (upper I hi P x a g)
          (arr (Initial.conclusion I lo P x a r) (test I lo hi P x a f g c)))))
def atI (n : Nat) := Transport35.dataAt n all fun x a =>
  all (familyMap x (Transport35.level x a lo) (Transport35.level x a hi)) fun f =>
  all (send I hi x a) fun g => all (agree I lo x a f g) fun c =>
  all (Initial.family I lo x a) (target x a f g c)

variable (Γ : Env) (n : Nat) (hn : n = 0 ∨ n = 1)

theorem localitySort : Judges Γ (localUnary 0) (.univ 1) := by
  exact closed (TT.checked 160 (by decide +kernel)) Γ

include hn
theorem rawTyped : Judges Γ (raw n) ((MarkedRows.concrete 0).fn (atI n 0)) := by
  have h : Every .empty (op n) (rule n 0) := by
    rcases hn with rfl|rfl
    · exact ready0
    · exact ready1
  have k := (((h.closed 0 Γ).app (.basic .interval)).app (.basic .lo)).app (.basic .hi)
  have l := (k.app (.basic .intervalSet)).app (Promotion.DiagramTest.pTyped Γ)
  rcases hn with rfl|rfl <;> exact l.app (Categories.simplicialTyped Γ)

def fromLocal (n : Nat) := Expr.bind .lam (localUnary 0)
  (.two .app (raw n) (MarkedRows.edgeOp (.var 0)))
theorem fromLocalTyped : Judges Γ (fromLocal n) ((localUnary 0).fn (atI n 0)) := by
  have v : Judges (Γ.bind (localUnary 0)) (.var 0) (localUnary 0) := .here
  have z := (rawTyped (Γ.bind (localUnary 0)) n hn).applyFn (MarkedRows.edgeTyped v)
  rcases hn with rfl|rfl <;> exact .lam (localitySort Γ) z
end Family

end RSTT.FlatParameters.Derivation.Glue36
