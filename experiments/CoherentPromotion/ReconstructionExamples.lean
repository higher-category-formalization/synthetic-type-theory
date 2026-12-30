import FlatParameters.PromotionReconstruction
import FlatParameters.FixedHorn

/-! Reconstruct a locally based triangle and use the result to obtain the
equivalence with the bottom side fixed, including its identification. -/

open RSTT RSTT.TT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open TT.Form TT.Induction Disjunction Horn Promotion Promotion.Geometry
open Promotion.Corners.Trace
set_option maxRecDepth 32000
set_option maxHeartbeats 6300000

namespace ReconstructionExamples

def hypothesis (d w y : Form) :=
  let a := bottom I lo d
  arr (all I fun i => TT.rezk (app a i)) (arr (all I fun i => TT.segal (app a i))
    (arr (TT.innerAt (lam I fun _ => a)) (arr (constantValue I lo a (take d w))
    (arr (literalUnit d w)
    (arr (all I fun i => all I fun j => all (two d i j) fun x => all I fun r =>
      eq (app (fst (three w j (constLine I i) x)) r) x)
    (arr (Interpolation.detection I lo hi meet d) y))))))

def statement := all (domain I) fun d => all (rows d) fun w =>
  let a := bottom I lo d
  let q := lam (TT.dsections a) (TT.localEdge a)
  let r := Geometry.restrict I lo meet low same uniq d
  let u := lam (TT.dsections (Geometry.diagonal I d))
    (realize I meet (normalized d (select d w)))
  hypothesis d w (all (pathSystem I meet d) fun z =>
    arr (app q (fst (app r z))) (eq (app u (fst (snd (app r z)))) z))

example (Γ : Env) : Judges Γ Interpolation.recovery (statement 0) :=
  Interpolation.recoverTyped Γ

open Promotion.Corners.Trace.Rows (D H)
def useAt :=
  let v := evaluate ((Interpolation.Square.atData.wk 0).wk 0) (.var 1) (.var 0)
  let m := Expr.two .app ((Extension.ready.wk 0).wk 0) v
  evaluate (FixedHorn.lifted FixedHorn.forth) (D 9) m
def useProof := Extension.block (.bind .lam (Interpolation.Units.stationary 7)
  (.bind .lam (Interpolation.Square.test 8) useAt))
def result := all (domain I) fun d => all (rows d) fun w =>
  hypothesis d w (FixedHorn.allFixed d)

example (Γ : Env) : Judges Γ useProof (result 0) := by
  let Δ := Extension.context Γ
  let b := Interpolation.Units.stationary 7
  let e := Interpolation.Square.test 8
  have r := Extension.rezTyped Γ
  have s := (Extension.segTyped Γ).wk (Extension.rez 2)
  have j := ((Rows.innerTyped Γ).wk (Extension.rez 2)).wk (Extension.seg 3)
  have c := (((Rows.constantTyped Γ).wk (Extension.rez 2)).wk (Extension.seg 3)).wk (Rows.J 4)
  have u := ((((Input.unitTyped Γ).wk (Extension.rez 2)).wk (Extension.seg 3)).wk
    (Rows.J 4)).wk (Rows.C 5)
  have p := Interpolation.Square.stationarity Γ
  have q := ((((((Interpolation.Square.testTyped Γ).wk (Extension.rez 2)).wk
    (Extension.seg 3)).wk (Rows.J 4)).wk (Rows.C 5)).wk (Extension.unit 6)).wk b
  have m := ((((Interpolation.Square.atDataTyped Γ).wk b).wk e).app
    ((Judges.here (Γ:=Δ) (a:=b)).wk e)).app (Judges.here (Γ:=Δ.bind b) (a:=e))
  have n := (((Extension.readyTyped Γ).wk b).wk e).app m
  have w := ((FixedHorn.fixedTyped ((Δ.bind b).bind e)).app (((Extension.dVar Γ).wk b).wk e)).app n
  exact .lam (Input.dTyped Γ) (.lam (Input.hTyped Γ) (.lam r (.lam s (.lam j
    (.lam c (.lam u (.lam p (.lam q w))))))))

end ReconstructionExamples
