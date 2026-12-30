import FlatParameters.ShortActionData

namespace RSTT.FlatParameters.ShortAction
open TT TT.Form Derivation LocalSelection TransportStart TransportStart.Action
set_option maxRecDepth 39000
set_option maxHeartbeats 12500000

def marked (a : Form) := Form.sum (TT.dsections a) (app (take a))
def rim (a : Form) := Form.sum (ShortEdges.pairing a) fun z => app (take a) (fst z)
def first := lam (marked A) fun z =>
  pair (marked B) (Action.post F (fst z)) (app (app H (fst z)) (snd z))
def second := lam (rim A) fun z =>
  pair (rim B) (entry B F z) (app (app H (fst (fst z))) (snd z))
def left := invertible (marked A 4) (marked B 4) (first 4)
def right := invertible (rim A 4) (rim B 4) (second 4)
def raw := Expr.two .app (evaluate (evaluate (evaluate
  (evaluate Arrow.linesOp (I 4) (lo 4)) (hi 4) (A 4)) (B 4) (F 4)) P Q) (H 4)
def claim := left.fn (atOne.fn right)
theorem rawTyped (Γ : Env) : Judges (context Γ) raw claim := by
  have a : Judges (context Γ) (A 4) edge :=
    ofOld (g:=baseData) (TT.checked 60 rfl) (legal Γ)
  have b : Judges (context Γ) (B 4) edge :=
    ofOld (g:=baseData) (TT.checked 60 rfl) (legal Γ)
  have w : Judges (context Γ) (F 4) (transformation A B 4) :=
    ofOld (g:=baseData) (TT.checked 80 rfl) (legal Γ)
  have p : Judges (context Γ) P ((TT.dsections A 4).fn (.univ 0)) :=
    ofOld (g:=baseData) (TT.checked 130 (by decide +kernel)) (legal Γ)
  have q : Judges (context Γ) Q ((TT.dsections B 4).fn (.univ 0)) :=
    ofOld (g:=baseData) (TT.checked 130 (by decide +kernel)) (legal Γ)
  have i : Judges (context Γ) (I 4) (.univ 0) := .basic .interval
  have l : Judges (context Γ) (lo 4) (I 4) := .basic .lo
  have r : Judges (context Γ) (hi 4) (I 4) := .basic .hi
  have k := (((Arrow.linesTyped _).app i).app l).app r
  exact (((((k.app a).app b).app w).app p).app q).app (hTyped Γ)

theorem beta : Conv claim desired := by
  have x : Conv (marked A 4) u := .bind (.refl _) .beta
  have y : Conv (marked B 4) v := .bind (.refl _) .beta
  have j : Conv (first 4) f :=
    .bind x (.pack (convWk y) (.refl _) (.refl _))
  have h : Conv (rim A 4) source := .bind (.refl _) .beta
  have k : Conv (rim B 4) target := .bind (.refl _) .beta
  have t : Conv (second 4) act :=
    .bind h (.pack (convWk k) (.refl _) (.refl _))
  have e : Conv (atOne.fn right) (atOne.fn out) :=
    .bind (.refl _) (convWk (GluingHorn.mapCongr h k t))
  exact .bind (GluingHorn.mapCongr x y j) (convWk e)

theorem mainTyped (Γ : Env) : Judges (context Γ) raw desired :=
  (rawTyped Γ).conv ((markedTyped Γ).fn ((atOneTyped Γ).fn (outTyped Γ))) beta

end RSTT.FlatParameters.ShortAction
