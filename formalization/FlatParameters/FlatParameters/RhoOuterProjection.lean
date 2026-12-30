import FlatParameters.RhoOuterMap

/-! Compatibility with the genuine projection of two arrows and the action on their common source path. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Outer.Ordinary

def pathLift (i b x w : Form) :=
  let u := fst (app (fst w) b)
  let v := fst (app (fst (snd w)) b)
  lam (eq u v) (basePair i b x w)
def imageLaw (n : Nat) (i b x a : Form) := all (raw i b x a) fun w =>
  eq (app (pathLift i b x w) (fst (atCorner n b x a w)))
    (app (pathLift i b x w) (ap (PairPaths.project x a) (snd (snd w))))

open Squares (X A stage)
open Pullback.Standard.Variables (checkAfter)
namespace Context
def sources (b w : Form) := eq (fst (app (fst w) b)) (fst (app (fst (snd w)) b))
def linePath (_b x a w : Form) := ap (PairPaths.project x a) (snd (snd w))
def comparePath (n : Nat) :=
  let f := evaluate (shift 0 (pathProof n 0)) (X 6) (A 6)
  Expr.two .app (evaluate f (app (fst W) lo 6) (app (fst (snd W)) lo 6)) (snd (snd W) 6)
def pointwise (n : Nat) :=
  eq (fst (atCorner n lo X A W)) (linePath lo X A W)
theorem liftTyped0 (Γ : Env) :
    Judges (Context.source Γ 0) (pathLift I lo X W 6)
      ((sources lo W 6).fn (Pullback.Standard.base 6)) :=
  checkAfter (u:=pathLift i b x (free 4) 5) (t:=arr (sources b (free 4)) (bases i b x) 5)
    (inHorn 0) (oneMore Γ 0) (by decide +kernel)
theorem projectedTyped0 (Γ : Env) :
    Judges (Context.source Γ 0) (linePath lo X A W 6) (sources lo W 6) :=
  checkAfter (u:=linePath b x a (free 4) 5) (t:=sources b (free 4) 5)
    (inHorn 0) (oneMore Γ 0) (by decide +kernel)
theorem comparePathTyped0 (Γ : Env) :
    Judges (Context.source Γ 0) (comparePath 0) (pointwise 0 6) := by
  have w : Judges (Context.source Γ 0) (W 6) (horns 6) := .here
  have q := ((pathChecked0.closed 0 (Context.source Γ 0)).app
    ((Family.xTyped Γ 0).wk (horns 5))).app ((Family.aTyped Γ 0).wkFn (horns 5))
  have y : Judges (Context.source Γ 0) (app (fst W) lo 6) (Family.whole 6) :=
    w.fst.app (.basic .lo)
  have z : Judges (Context.source Γ 0) (app (fst (snd W)) lo 6) (Family.whole 6) :=
    w.snd.fst.app (.basic .lo)
  have t := (q.app y).app z
  refine Literal.castType (t.app w.snd.snd) ?_
  decide +kernel

theorem liftTyped1 (Γ : Env) :
    Judges (Context.source Γ 1) (pathLift I lo X W 6)
      ((sources lo W 6).fn (Pullback.Standard.base 6)) :=
  checkAfter (u:=pathLift i b x (free 4) 5) (t:=arr (sources b (free 4)) (bases i b x) 5)
    (inHorn 1) (oneMore Γ 1) (by decide +kernel)
theorem projectedTyped1 (Γ : Env) :
    Judges (Context.source Γ 1) (linePath lo X A W 6) (sources lo W 6) :=
  checkAfter (u:=linePath b x a (free 4) 5) (t:=sources b (free 4) 5)
    (inHorn 1) (oneMore Γ 1) (by decide +kernel)
theorem comparePathTyped1 (Γ : Env) :
    Judges (Context.source Γ 1) (comparePath 1) (pointwise 1 6) := by
  have w : Judges (Context.source Γ 1) (W 6) (horns 6) := .here
  have q := ((pathChecked1.closed 0 (Context.source Γ 1)).app
    ((Family.xTyped Γ 1).wk (horns 5))).app ((Family.aTyped Γ 1).wkFn (horns 5))
  have y : Judges (Context.source Γ 1) (app (fst W) lo 6) (Family.whole 6) :=
    w.fst.app (.basic .lo)
  have z : Judges (Context.source Γ 1) (app (fst (snd W)) lo 6) (Family.whole 6) :=
    w.snd.fst.app (.basic .lo)
  have t := (q.app y).app z
  refine Literal.castType (t.app w.snd.snd) ?_
  decide +kernel
end Context

def over (n : Nat) := Expr.bind .lam (horns 5)
  (.two .ap (pathLift I lo X Context.W 6) (Context.comparePath n))
theorem commutesTyped0 (Γ : Env) : Judges (stage Γ 0) (over 0) (imageLaw 0 I lo X A 5) :=
  .lam (hornsTyped0 Γ) (Judges.ap (Context.liftTyped0 Γ) (Context.cornerTyped0 Γ).fst
    (Context.projectedTyped0 Γ) (Context.comparePathTyped0 Γ))
theorem commutesTyped1 (Γ : Env) : Judges (stage Γ 1) (over 1) (imageLaw 1 I lo X A 5) :=
  .lam (hornsTyped1 Γ) (Judges.ap (Context.liftTyped1 Γ) (Context.cornerTyped1 Γ).fst
    (Context.projectedTyped1 Γ) (Context.comparePathTyped1 Γ))
end Outer.Ordinary
end RSTT.FlatParameters.Derivation.Promotion.Rho
