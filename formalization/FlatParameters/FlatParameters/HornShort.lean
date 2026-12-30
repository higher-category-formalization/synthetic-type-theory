import FlatParameters.HornMarked

namespace RSTT.FlatParameters.TransportHorn
open TT TT.Form Derivation LocalSelection TransportFactor
set_option maxRecDepth 39000
set_option maxHeartbeats 12500000

def point := fst (app (ShortEdges.map A) z)
def predicate := lam (TT.dsections A) (TT.localEdge A)
def shell (a : Form) := isEquiv (along a) (tagged a) (output a)
theorem alongBeta : Conv (along A 1) (flagged A 1) := by
  have c := Conv.trans ShortEdges.firstβ
    (show Conv (fst (app (TT.toBoundary A) z) 2) (TT.side z 2) from .trans (.one .beta) .fst)
  have b : Conv (app predicate point 2) (app predicate (TT.side z) 2) :=
    .two (.refl _) c
  have p : Conv (app predicate point 2) (TT.localEdge A point 2) := .beta
  exact .bind (.refl _) (.trans .beta (.trans p.symm (.trans b .beta)))

theorem taggedBeta : Conv (tagged A 1) (marked A 1) := .bind (.refl _) .beta
theorem outputBeta : Conv (output A 1) (read A 1) :=
  .bind alongBeta (.pack (convWk taggedBeta) (.refl _) (.refl _))
theorem testBeta : Conv (shell A 1) (tested A 1) :=
  GluingHorn.mapCongr alongBeta taggedBeta outputBeta

def useRaw := Expr.two .app ShortEdges.proof (.var 0)
def input := ShortEdges.lower A 1
def short := Expr.bind .lam edge (.bind .lam input
  (.two .app (raw.wk 0) (.two .app (useRaw.wk 0) (.var 0))))

theorem flagTyped (Γ : Env) : Judges (Γ.bind edge) (flagged A 1) (.univ 0) :=
  ofOld (g:=[edge]) (TT.checked 130 (by decide +kernel)) (Extends.empty.bind _)
theorem seenTyped (Γ : Env) : Judges (Γ.bind edge) (marked A 1) (.univ 0) :=
  ofOld (g:=[edge]) (TT.checked 130 (by decide +kernel)) (Extends.empty.bind _)
theorem diagTyped (Γ : Env) :
    Judges (Γ.bind edge) (projection A 1) ((flagged A 1).fn (LocalSelection.sections 1)) :=
  ofOld (g:=[edge]) (TT.checked 130 (by decide +kernel)) (Extends.empty.bind _)

theorem readTyped (Γ : Env) :
    Judges (Γ.bind edge) (read A 1) ((flagged A 1).fn (marked A 1)) := by
  let x := flagged A 1
  have h := seenTyped Γ
  have y := Judges.here (Γ:=Γ.bind edge) (a:=x)
  have r := ((opTyped Γ).wkFn x).applyFn y.fst
  have c : Judges ((Γ.bind edge).bind x)
      (TT.localEdge A (fst (app (ShortEdges.map A) (fst z))) 2) (.univ 0) :=
    ofOld (g:=[x,edge]) (TT.checked 130 (by decide +kernel))
      (Extends.bind (Extends.empty.bind _) _)
  have p : Conv (TT.localEdge A (fst (app (ShortEdges.map A) (fst z))) 2)
      (TT.localEdge A (TT.side (fst z)) 2) := by
    let w := fst (app (ShortEdges.map A) (fst z))
    have j : Conv (app predicate w 2) (TT.localEdge A w 2) := .beta
    have e : Conv (app predicate w 2) (app predicate (TT.side (fst z)) 2) :=
      .two (.refl _) (.trans (.one .beta) .fst)
    exact .trans j.symm (.trans e .beta)
  exact .lam (flagTyped Γ) (.pack (h.wk x) r (y.snd.conv c p.symm))

theorem testTyped (Γ : Env) : Judges (Γ.bind edge) (tested A 1) (.univ 0) :=
  invertibleTyped (flagTyped Γ) (seenTyped Γ) (readTyped Γ)

theorem shortTyped (Γ : Env) : Judges Γ short (rule 0) := by
  have m : Judges (Γ.bind edge) input (.univ 0) :=
    ofOld (g:=[edge]) (TT.checked 90 (by decide +kernel)) (Extends.empty.bind _)
  have t := testTyped Γ
  have r := (ShortEdges.proofTyped (Γ.bind edge)).app (Judges.here (Γ:=Γ) (a:=edge))
  have k := (rawTyped Γ).wk input
  have v := (r.wk input).app (Judges.here (Γ:=Γ.bind edge) (a:=input))
  exact .lam (edgeTyped Γ) (.lam m ((k.app v).conv (t.wk input) (convWk testBeta)))

end RSTT.FlatParameters.TransportHorn
