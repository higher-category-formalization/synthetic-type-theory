import FlatParameters.RhoPathProjection

/-! The horn map, the projection from a horn in the total type, and the comparison on the common vertex. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Outer.Ordinary

def projection (i b x a : Form) := lam (raw i b x a) fun w =>
  basePair i b x w (ap (PairPaths.project x a) (snd (snd w)))
def displayProjection (i b x a : Form) := lam (total i b x a) fst
def projected (n : Nat) (i b x a : Form) (w : Form) :=
  app (displayProjection i b x a) (app (decompose n i b x a) w)
def commutes (n : Nat) (i b x a : Form) := all (raw i b x a) fun w =>
  eq (projected n i b x a w) (app (projection i b x a) w)

open Squares (X A stage)
open Pullback.Standard (displayedTotal)
open Pullback.Standard.Variables (checkAfter)
def horns := raw I lo X A
def toBase := projection I lo X A
def decomp (n : Nat) := decompose n I lo X A
namespace Context
open Transpose (add)
def i := free 0
def b := free 1
def x := free 2
def a := free 3
def scope (n : Nat) :=
  (((Scope.empty.bind (.univ 0)).bind (i 1)).bind (.univ n)).bind (arr x (U 0) 3)
def args := add (add (add (add (fun _ => .univ 0) (I 0)) (lo 0)) (X 5)) (A 5)
theorem assignment (Γ : Env) (n : Nat) :
    SubOK (scope n).env (stage Γ n) args := by
  unfold scope args
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact Family.aTyped Γ n)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact Family.xTyped Γ n)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact .basic .lo)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact .basic .interval)
  intro k t ρ w
  cases w.1
end Context
open Context (i b x a)

theorem hornsTyped0 (Γ : Env) : Judges (stage Γ 0) (horns 5) (.univ 0) :=
  checkAfter (u:=raw i b x a 4) (t:=.univ 0) (Context.scope 0) (Context.assignment Γ 0) (by decide +kernel)
theorem projectionTyped0 (Γ : Env) : Judges (stage Γ 0) (toBase 5) (arr horns Pullback.Standard.base 5) :=
  checkAfter (u:=projection i b x a 4) (t:=arr (raw i b x a) (bases i b x) 4) (Context.scope 0) (Context.assignment Γ 0) (by decide +kernel)

theorem hornsTyped1 (Γ : Env) : Judges (stage Γ 1) (horns 5) (.univ 1) :=
  checkAfter (u:=raw i b x a 4) (t:=.univ 1) (Context.scope 1) (Context.assignment Γ 1) (by decide +kernel)
theorem projectionTyped1 (Γ : Env) : Judges (stage Γ 1) (toBase 5) (arr horns Pullback.Standard.base 5) :=
  checkAfter (u:=projection i b x a 4) (t:=arr (raw i b x a) (bases i b x) 4) (Context.scope 1) (Context.assignment Γ 1) (by decide +kernel)

namespace Context
def W := free 5
def P := free 6
def link (b x a w : Form) :=
  let f := fst w
  let g := fst (snd w)
  PairPaths.code x a (fst (app f b)) (fst (app g b)) (snd (app f b)) (snd (app g b))
def part (i b x a w p : Form) :=
  let f := fst w
  let g := fst (snd w)
  above i b x a (first i f) (first i g) (fst p) (second i f) (second i g) (snd p)
def sectionsOver (i b x a w p : Form) :=
  Pullback.displayed i b x a (first i (fst w)) (first i (fst (snd w))) (fst p)
def inHorn (n : Nat) := (scope n).bind (raw i b x a 4)
def inCode (n : Nat) := (inHorn n).bind (link b x a (free 4) 5)
def source (Γ : Env) (n : Nat) := (stage Γ n).bind (horns 5)
def pairContext (Γ : Env) (n : Nat) := (source Γ n).bind (link lo X A W 6)
def extend := FlatParameters.lift args
def extendPair := FlatParameters.lift extend
theorem oneMore (Γ : Env) (n : Nat) :
    SubOK (inHorn n).env (source Γ n) extend :=
  SubOK.under (μ:=.plain) (b:=raw i b x a 4) (assignment Γ n)
theorem twoMore (Γ : Env) (n : Nat) :
    SubOK (inCode n).env (pairContext Γ n) extendPair :=
  SubOK.under (μ:=.plain) (b:=link b x a (free 4) 5) (oneMore Γ n)
theorem linkTyped0 (Γ : Env) : Judges (source Γ 0) (link lo X A W 6) (.univ 0) :=
  checkAfter (u:=link b x a (free 4) 5) (t:=.univ 0) (inHorn 0)
    (oneMore Γ 0) (by decide +kernel)
theorem linkTyped1 (Γ : Env) : Judges (source Γ 1) (link lo X A W 6) (.univ 1) :=
  checkAfter (u:=link b x a (free 4) 5) (t:=.univ 1) (inHorn 1)
    (oneMore Γ 1) (by decide +kernel)
theorem cornerTyped0 (Γ : Env) : Judges (source Γ 0) (atCorner 0 lo X A W 6) (link lo X A W 6) :=
  checkAfter (u:=atCorner 0 b x a (free 4) 5) (t:=link b x a (free 4) 5) (inHorn 0)
    (oneMore Γ 0) (by decide +kernel)
theorem cornerTyped1 (Γ : Env) : Judges (source Γ 1) (atCorner 1 lo X A W 6) (link lo X A W 6) :=
  checkAfter (u:=atCorner 1 b x a (free 4) 5) (t:=link b x a (free 4) 5) (inHorn 1)
    (oneMore Γ 1) (by decide +kernel)
theorem baseTyped0 (Γ : Env) : Judges (pairContext Γ 0) (basePair I lo X W (fst P) 7) (Pullback.Standard.base 7) :=
  checkAfter (u:=basePair i b x (free 4) (fst (free 5)) 6) (t:=bases i b x 6) (inCode 0)
    (twoMore Γ 0) (by decide +kernel)
theorem baseTyped1 (Γ : Env) : Judges (pairContext Γ 1) (basePair I lo X W (fst P) 7) (Pullback.Standard.base 7) :=
  checkAfter (u:=basePair i b x (free 4) (fst (free 5)) 6) (t:=bases i b x 6) (inCode 1)
    (twoMore Γ 1) (by decide +kernel)
end Context
end Outer.Ordinary
end RSTT.FlatParameters.Derivation.Promotion.Rho
