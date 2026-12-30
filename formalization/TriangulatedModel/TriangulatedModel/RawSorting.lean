import FlatParameters.IntervalSorting

/-! # Both projections of sorting in the raw flat-parameter theory -/
namespace RSTT.Triangulated.Context.A2.Raw
open TT FlatParameters
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

def script (s r p : Expr) :=
  Expr.bind .lam Triangle.I (.bind .lam Triangle.I
    (.pack s (evaluate (.basic .join) (.var 1) (.var 0))
      (.pack r (evaluate (.basic .meet) (.var 1) (.var 0)) p)))

theorem form : ∃ s r p, Triangle.canonical = script s r p := ⟨_,_,_,rfl⟩

def replace (x y p : Expr) := Expr.subst 0 y (Expr.subst 1 (x.wk 0) p)

theorem pack (x y s r p : Expr) :
    Conv (evaluate (script s r p) x y)
      (.pack (replace x y s) (evaluate (.basic .join) x y)
        (.pack (replace x y r) (evaluate (.basic .meet) x y) (replace x y p))) := by
  apply Conv.trans (.two .beta (.refl _))
  apply Conv.trans .beta
  simp only [evaluate,Expr.subst,replace,Nat.reduceAdd,Nat.reduceBEq,Nat.reduceLT,ite_true,ite_false,
    Bool.false_eq_true,Expr.sub_wk]
  exact .refl _

theorem comparison (x y : Expr) :
    Conv (Triangle.first (evaluate Triangle.ordering x y)) (evaluate (.basic .join) x y) ∧
    Conv (Triangle.second (evaluate Triangle.ordering x y)) (evaluate (.basic .meet) x y) := by
  obtain ⟨s,r,p,w⟩ := form
  have e := Triangle.orderingBeta
  rw [w] at e
  have h := Conv.trans (.two (.two e (.refl _)) (.refl _)) (pack x y s r p)
  exact ⟨.trans (.one h) .fst,.trans (.one (.trans (.one h) .snd)) .fst⟩

end RSTT.Triangulated.Context.A2.Raw
