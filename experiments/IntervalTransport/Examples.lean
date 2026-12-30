import FlatParameters.Transport35Preserves

/-! Read the transport theorem without using its statement or map aliases.
The vertical line varies only the second component. The endpoint
assignment evaluates the selected lift on the final point. -/
namespace IntervalTransportExamples
open RSTT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product)
open Promotion.DiagramTest (P)
open Transport35.Product (X A B W H)
set_option maxRecDepth 30000
set_option maxHeartbeats 5700000

def path (u : Form) := lam I fun j => pair (product X I) u j
def side (b : Form) := lam X fun u => app A (pair (product X I) u b)
def fibre (u : Form) := lam I fun j => app A (pair (product X I) u j)
def vertical := all X fun u => TT.hasLocal (fibre u)
def select := lam X fun u => app W (path u)
def endpoint (h : Form) := lam X fun u =>
  lam (app (fibre u) lo) fun y => app (fst (two h u y)) hi
def marked (h : Form) :=
  all (arr I X) fun line =>
    let start := lam I fun j => app (side lo) (app line j)
    let stop := lam I fun j => app (side hi) (app line j)
    let change := lam I fun j => app (endpoint h) (app line j)
    all (TT.dsections start) fun t => arr (two P start t)
      (two P stop (lam I fun j => two change j (app t j)))

def under (n : Nat) (q : Expr) :=
  Expr.bind .pi (.univ n)
    (.bind .pi (arr B (U 0) 1)
      (.bind .pi (Categories.pointRezk (B 2) (A 2))
        (.bind .pi (Triangle.inner (B 3) (A 3))
          (.bind .pi (Categories.coherent (B 4) (A 4)) q))))

example (Γ : Env) : Judges Γ (Transport35.proof 0) (under 0 (marked select 5)) :=
  Transport35.transportTyped0 Γ
example (Γ : Env) : Judges Γ (Transport35.proof 1) (under 1 (marked select 5)) :=
  Transport35.transportTyped1 Γ
example (Γ : Env) : Judges Γ (Transport35.arbitrary 0) (under 0 (all vertical marked 5)) :=
  Transport35.arbitraryTyped0 Γ
example (Γ : Env) : Judges Γ (Transport35.arbitrary 1) (under 1 (all vertical marked 5)) :=
  Transport35.arbitraryTyped1 Γ

end IntervalTransportExamples
