import FlatParameters.LimitCone

/-! Locality for Σ y:T, Π w:X, y=u(w), over an arbitrary small indexing type. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Limits
open Script Sorting
def univ := Expr.univ 0

def limitType (n : Nat) := withDiagram n piT fun a b j t _ x u =>
  orth a b j (object t (lam t (equation x u)))

def reach := TT.Form.arr (TT.Form.free 0) (TT.Form.free 1) 2
def test := TT.restrictAt (TT.Form.free 0) (TT.Form.free 1) (TT.Form.free 2) (TT.Form.free 3) 4
def input := TT.Form.arr (TT.Form.free 5) (TT.Form.free 3) 6
def field := lam (free 3) (equation (free 5) (free 6))
def ctxt (Γ : Env) := (((((((Γ.bind univ).bind univ).bind reach).bind univ).bind test).bind univ).bind input)
def use (k : Expr) := evaluate (evaluate k (.var 6) (.var 5)) (.var 4) (.var 3)
def fulfill := Expr.two .app (evaluate (use total) (field 7).raw (.var 2))
  (.two .app (evaluate (use pathFamily) (.var 2) (.var 1)) (.var 0))
def limit := Expr.bind .lam univ (.bind .lam univ (.bind .lam reach (.bind .lam univ
  (.bind .lam test (.bind .lam univ (.bind .lam input fulfill))))))

theorem limitTyped (Γ : Env) : Judges Γ limit (limitType 0).read := by
  have r : Judges ((Γ.bind univ).bind univ) reach univ :=
    ofOld (g:=[univ,univ]) (TT.checked 45 rfl) (Extends.bind (Extends.bind Extends.empty _) _)
  have s : Judges ((((Γ.bind univ).bind univ).bind reach).bind univ) test univ :=
    ofOld (g:=[univ,reach,univ,univ]) (TT.checked 85 rfl) (Extends.bind (Extends.bind (Extends.bind (Extends.bind Extends.empty _) _) _) _)
  have d : Judges ((((((Γ.bind univ).bind univ).bind reach).bind univ).bind test).bind univ) input univ :=
    ofOld (g:=[univ,test,univ,reach,univ,univ]) (TT.checked 50 rfl)
      (Extends.bind (Extends.bind (Extends.bind (Extends.bind (Extends.bind (Extends.bind Extends.empty _) _) _) _) _) _)
  let Δ := ctxt Γ
  have a : Judges Δ (.var 6) univ := (((((Judges.here.wk _).wk _).wk _).wk _).wk _).wk _
  have b : Judges Δ (.var 5) univ := ((((Judges.here.wk _).wk _).wk _).wk _).wk _
  have j : Judges Δ (.var 4) ((Expr.var 6).fn (.var 5)) := (((Judges.here.wk _).wk _).wk _).wk _
  have t : Judges Δ (.var 3) univ := ((Judges.here.wk _).wk _).wk _
  have e : Judges Δ (.var 2) (((test.wk 0).wk 0).wk 0) := (Judges.here.wk _).wk _
  have x : Judges Δ (.var 1) univ := Judges.here.wk _
  have u : Judges Δ (.var 0) (input.wk 0) := .here
  have v : Judges Δ (field 7).raw ((Expr.var 3).fn univ) :=
    ofOld (g:=[input,univ,test,univ,reach,univ,univ]) (TT.checked 85 rfl)
      (Extends.bind (Extends.bind (Extends.bind (Extends.bind (Extends.bind (Extends.bind (Extends.bind Extends.empty _) _) _) _) _) _) _)
  have c := ((((totalTyped Δ).app a).app b).app j).app t
  have l := ((((pathFamilyTyped Δ).app a).app b).app j).app t
  have q := ((l.app e).app x).app u
  have w := ((c.app v).app e).app q
  exact .lam (.typeU _) (.lam (.typeU _) (.lam r (.lam (.typeU _) (.lam s
    (.lam (.typeU _) (.lam d w))))))

end Limits
end RSTT.FlatParameters.Derivation
