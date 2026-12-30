import FlatParameters.TriangleRestore

/-! For every map from the two-simplex into the base, restriction on the fixed bottom side is an equivalence. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Triangular
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

open Squares (A parameter completeness innerness choices)

def familyOn (a f : Form) :=
  lam I fun i => lam I fun j => lam (le j i) fun p => app a (app f (TT.triangleAt i j p))
def intrinsic (d : Form) := app code d

def atTriangles (n : Nat) (q : Expr) := Expr.bind .pi (.univ n)
  (.bind .pi parameter (.bind .pi completeness (.bind .pi innerness
    (.bind .pi choices (.bind .pi triangleInput q)))))
def bindInputs (n : Nat) (p : Expr) := Expr.bind .lam (.univ n)
  (.bind .lam parameter (.bind .lam completeness (.bind .lam innerness
    (.bind .lam choices (.bind .lam triangleInput p)))))

theorem underInputs {Γ : Env} {n : Nat} {p q : Expr} (h : Judges (context Γ n) p q) :
    Judges Γ (bindInputs n p) (atTriangles n q) :=
  .lam (.typeU n) (.lam (Judges.fn Judges.here (.typeU 0))
    (.lam (Squares.completenessTyped Γ n) (.lam (Squares.innernessTyped Γ n)
      (.lam (Squares.choicesTyped Γ n) (.lam (inputTyped Γ n) h)))))

theorem familyOnTyped (Γ : Env) (n : Nat) :
    Judges (context Γ n) (familyOn A F 6) (diagram 0) := by
  let Δ := context Γ n
  have v := ((((display Γ n).wkFn (I 0)).wkFn (I 0)).wkFn order).applyFn
    (((((feature Γ n).wkFn (I 0)).wkFn (I 0)).wkFn order).applyFn (pointTyped Δ))
  exact .lam (.basic .interval) (.lam (.basic .interval) (.lam (orderTyped Δ) v))

theorem intrinsicTyped (Γ : Env) (n : Nat) :
    Judges (context Γ n) (intrinsic (familyOn A F) 6) (.univ 0) := by
  have h : Expr.two .app (code 0) (familyOn A F 6) = intrinsic (familyOn A F) 6 := by
    decide +kernel
  exact Eq.mp (congrArg (fun z => Judges (context Γ n) z (.univ 0)) h)
    ((codeTyped (context Γ n)).app (familyOnTyped Γ n))

theorem intrinsicBeta : Conv (result 6) (intrinsic (familyOn A F) 6) :=
  .two (.refl _) ((conversion _ _ 70).get (by decide +kernel)).down

theorem fixedEdge (Γ : Env) (n : Nat) :
    Judges Γ (bindInputs n overTriangle) (atTriangles n (intrinsic (familyOn A F) 6)) :=
  underInputs ((overTriangleTyped Γ n).conv (intrinsicTyped Γ n) intrinsicBeta)

end RSTT.FlatParameters.Derivation.Promotion.Triangular
