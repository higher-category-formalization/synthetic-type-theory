import FlatParameters.FixedMap

namespace RSTT.FlatParameters.Derivation.FixedEdge
open TT TT.Form TT.Induction Disjunction LocalSelection
set_option maxRecDepth 39000
set_option maxHeartbeats 12500000

def line (Γ : Env) := (Γ.bind edge).bind (LocalSelection.sections 1)
def domain := source A Y 2
def codomain := target A Y 2
def stage (Γ : Env) := (line Γ).bind domain

theorem domainTyped (Γ : Env) : Judges (line Γ) domain (.univ 0) :=
  ofOld (g:=[LocalSelection.sections 1,edge]) (TT.checked 90 (by decide +kernel))
    (Extends.bind (Extends.empty.bind _) _)
theorem codomainTyped (Γ : Env) : Judges (line Γ) codomain (.univ 0) :=
  ofOld (g:=[LocalSelection.sections 1,edge]) (TT.checked 90 (by decide +kernel))
    (Extends.bind (Extends.empty.bind _) _)

def a := app A lo 3
def x := app (TT.diag point) lo 3
def y := app (TT.side point) lo 3
def v := app Y lo 3
def environment := [domain,LocalSelection.sections 1,edge]
theorem legal (Γ : Env) : Extends (stage Γ) environment :=
  Extends.bind (Extends.bind (Extends.empty.bind _) _) _
theorem mapTyped (Γ : Env) : Judges (line Γ) (forget A Y 2) (domain.fn codomain) := by
  have i : Judges (stage Γ) a (.univ 0) := ofOld (TT.checked 65 rfl) (legal Γ)
  have j : Judges (stage Γ) x a := ofOld (TT.checked 75 rfl) (legal Γ)
  have l : Judges (stage Γ) y a := ofOld (TT.checked 75 rfl) (legal Γ)
  have h : Judges (stage Γ) v a := ofOld (TT.checked 75 rfl) (legal Γ)
  have c₀ : Judges (stage Γ) (TT.common point 3) (.two .ident
      (app (TT.app₂ point lo lo) (app (constant .botLe) lo) 3)
      (app (TT.app₂ point lo lo) (app (constant .leSelf) lo) 3)) :=
    ofOld (TT.checked 95 (by decide +kernel)) (legal Γ)
  have c : Judges (stage Γ) (TT.common point 3) (.two .ident y x) :=
    c₀.conv (.ident i l j) (.two (.symm .beta) (.symm .beta))
  have r : Judges (stage Γ) (ap evaluateAtZero (snd z) 3) (.two .ident y v) := by
    have r₀ : Judges (stage Γ) (ap evaluateAtZero (snd z) 3) (.two .ident
        (app evaluateAtZero (TT.side point) 3) (app evaluateAtZero Y 3)) :=
      ofOld (TT.checked 95 (by decide +kernel)) (legal Γ)
    exact r₀.conv (.ident i l h) (.two .beta .beta)
  have d : Judges (stage Γ) (TT.diag point 3) (LocalSelection.sections 3) :=
    ofOld (TT.checked 85 rfl) (legal Γ)
  exact .lam (domainTyped Γ) (.pack ((codomainTyped Γ).wk domain) d
    (Judges.concat i j l h (Judges.reverse i l j c) r))
theorem testTyped (Γ : Env) : Judges (line Γ) (fixedTest A Y 2) (.univ 0) :=
  invertibleTyped (domainTyped Γ) (codomainTyped Γ) (mapTyped Γ)
theorem locTyped (Γ : Env) : Judges (line Γ) (TT.localEdge A Y 2) (.univ 0) :=
  ofOld (g:=[LocalSelection.sections 1,edge]) (TT.checked 115 (by decide +kernel))
    (Extends.bind (Extends.empty.bind _) _)

end RSTT.FlatParameters.Derivation.FixedEdge
