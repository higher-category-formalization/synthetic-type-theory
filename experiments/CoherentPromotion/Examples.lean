import FlatParameters.PromotionRows

/-! Consume the result on a square with a specific choice of lifts.
Expose the actual restriction equality by reducing the comparison code. -/

open RSTT RSTT.TT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open TT.Form TT.Induction Disjunction Horn Promotion Promotion.Geometry
set_option maxRecDepth 30000
set_option maxHeartbeats 4500000

namespace PromotionExamples

def D := free 0
def H := free 1
def Δ (Γ : Env) := (Input.stage Γ).bind Input.u
def M := normalized D (select D H)
def lifted (k : Expr) := evaluate (.two .app k D3) H3 (.var 0)
where
  D3 := D 3
  H3 := H 3

example (Γ : Env) :
    Judges (Δ Γ) (lifted startLocal)
      (all (two D lo lo) (fun x => eq (app (app (canonical I lo D low M) x) lo) x) 3) := by
  have d : Judges (Δ Γ) (D 3) Input.d :=
    ((Judges.here (Γ:=Γ) (a:=Input.d)).wk Input.h).wk Input.u
  have h := (Judges.here (Γ:=Γ.bind Input.d) (a:=Input.h)).wk Input.u
  exact (((startLocalTyped (Δ Γ)).app d).app h).app
    (Judges.here (Γ:=Input.stage Γ) (a:=Input.u))

example (Γ : Env) :
    Judges (Δ Γ) (lifted boundLocal) (two bearing D M 3) := by
  have d : Judges (Δ Γ) (D 3) Input.d :=
    ((Judges.here (Γ:=Γ) (a:=Input.d)).wk Input.h).wk Input.u
  have h := (Judges.here (Γ:=Γ.bind Input.d) (a:=Input.h)).wk Input.u
  exact (((boundLocalTyped (Δ Γ)).app d).app h).app
    (Judges.here (Γ:=Input.stage Γ) (a:=Input.u))

def explicitRestriction :=
  let k := Geometry.eval I (bottom I lo D) lo
  let l := Geometry.eval I (diagonal I D) lo
  let f := canonical I lo D low M
  all (two D lo lo) fun x => all (TT.dsections (diagonal I D)) fun g =>
    all (eq (app k (app f x)) (app l g)) fun p =>
    eq (app (restrict I lo meet low same uniq D) (realize I meet M g))
      (frame I lo D (app f x) g p)

example : Conv (two bearing D M 3) (explicitRestriction 3) := by
  apply Conv.trans (.two (.two (.two (.two (.two (.two (.two .beta
    (.refl _)) (.refl _)) (.refl _)) (.refl _)) (.refl _)) (.refl _)) (.refl _))
  apply Conv.trans (.two (.two (.two (.two (.two (.two .beta
    (.refl _)) (.refl _)) (.refl _)) (.refl _)) (.refl _)) (.refl _))
  apply Conv.trans (.two (.two (.two (.two (.two .beta
    (.refl _)) (.refl _)) (.refl _)) (.refl _)) (.refl _))
  apply Conv.trans (.two (.two (.two (.two .beta
    (.refl _)) (.refl _)) (.refl _)) (.refl _))
  apply Conv.trans (.two (.two (.two .beta (.refl _)) (.refl _)) (.refl _))
  apply Conv.trans (.two (.two .beta (.refl _)) (.refl _))
  apply Conv.trans (.two .beta (.refl _))
  exact .beta

end PromotionExamples
