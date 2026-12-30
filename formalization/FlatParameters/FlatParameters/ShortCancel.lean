import FlatParameters.ShortNaturality

namespace RSTT.FlatParameters.ShortAction
open TT TT.Form Derivation LocalSelection TransportStart TransportStart.Action
set_option maxRecDepth 39000
set_option maxHeartbeats 12500000

def shA := invertible before source readA
def shB := invertible afterT target readB
def across := invertible before afterT carried
def dgA := invertible before sa diagA
def dgB := invertible afterT sb diagB
def goal := invertible sa sb ps
def cancelShort := Expr.two .app (evaluate (evaluate (evaluate (evaluate
  Arrow.reflectOp before source) afterT target) readA readB) carried act) naturalShort
def cancelDiag := Expr.two .app (evaluate (evaluate (evaluate (evaluate
  Arrow.sendOp before sa) afterT sb) diagA diagB) carried ps) naturalDiag
theorem cancelShortTyped (Γ : Env) :
    Judges (context Γ) cancelShort (shA.fn (shB.fn (out.fn across))) := by
  have m := (((Arrow.reflectTyped _).app (beforeTyped Γ)).app (sourceTyped Γ)).app (afterTyped Γ)
  have t := ((m.app (targetTyped Γ)).app (readATyped Γ)).app (readBTyped Γ)
  exact ((t.app (carriedTyped Γ)).app (actTyped Γ)).app (naturalShortTyped Γ)
theorem cancelDiagTyped (Γ : Env) :
    Judges (context Γ) cancelDiag (dgA.fn (dgB.fn (across.fn goal))) := by
  have m := (((Arrow.sendTyped _).app (beforeTyped Γ)).app (saTyped Γ)).app (afterTyped Γ)
  have t := ((m.app (sbTyped Γ)).app (diagATyped Γ)).app (diagBTyped Γ)
  exact ((t.app (carriedTyped Γ)).app (psTyped Γ)).app (naturalDiagTyped Γ)

def choose := Expr.bind .lam datum
  (evaluate (.two .app (Expr.two .app TransportFactor.proof (.var 1)) (.one .fst (.var 0)))
    (.one .fst (.one .snd (.var 0))) (.one .snd (.one .snd (.var 0))))
theorem chooseTyped (Γ : Env) : Judges (Γ.bind edge) choose
    (datum.fn (TransportFactor.equivalence A 1)) := by
  have m := Judges.here (Γ:=Γ.bind edge) (a:=datum)
  have k := (TransportFactor.proofTyped ((Γ.bind edge).bind datum)).app
    ((Judges.here (Γ:=Γ) (a:=edge)).wk datum)
  exact .lam (datumTyped Γ) (((k.app m.fst).app m.snd.fst).app m.snd.snd)
def pickA := ((choose.wk 0).wk 0).wk 0
def pickB := (choose.wk 0).wk 0
theorem pickATyped (Γ : Env) : Judges (context Γ) pickA (s.fn dgA) :=
  (((chooseTyped Γ).wkFn edge).wkFn transformations).wkFn preservation
theorem pickBTyped (Γ : Env) : Judges (context Γ) pickB (t.fn dgB) :=
  ((chooseTyped (Γ.bind edge)).wkFn transformations).wkFn preservation
def lowerA := ShortEdges.lower A 4
def lowerB := ShortEdges.lower B 4
def sidesA := Expr.two .app TransportHorn.short (A 4)
def sidesB := Expr.two .app TransportHorn.short (B 4)
theorem sidesATyped (Γ : Env) : Judges (context Γ) sidesA (lowerA.fn shA) := by
  have a : Judges (context Γ) (A 4) edge := ofOld (g:=baseData) (TT.checked 60 rfl) (legal Γ)
  exact (TransportHorn.shortTyped _).app a
theorem sidesBTyped (Γ : Env) : Judges (context Γ) sidesB (lowerB.fn shB) := by
  have b : Judges (context Γ) (B 4) edge := ofOld (g:=baseData) (TT.checked 60 rfl) (legal Γ)
  exact (TransportHorn.shortTyped _).app b

end RSTT.FlatParameters.ShortAction
