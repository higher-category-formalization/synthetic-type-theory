import FlatParameters.RhoOrdinarySections

/-! Pair the projected horn with the displayed sections, then substitute the code of the actual source path. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Outer.Ordinary

open Squares (X A stage)
open Pullback.Standard (displayedTotal forget res forgetEdge target)
open Pullback.Standard.Variables (checkAfter)

open Context (link part sectionsOver pairContext W P)
open Pullback.Standard (displayed)
def atBase := basePair I lo X W (fst P)
def disp := sectionsOver I lo X A W P
open Transpose (add)
theorem back : Conv (disp 7) (app displayed atBase 7) := by
  let h := Pullback.displayed (free 0) (free 1) (free 2) (free 3) (free 4) (free 5) (free 6)
  let r := add (add (add (add (fun _ => Expr.univ 0) (I 7)) (lo 7)) (X 7)) (A 7)
  let a := add (add (add r (first I (fst W) 7)) (first I (fst (snd W)) 7)) (fst P 7)
  let b := add (add (add r (fst atBase 7)) (fst (snd atBase) 7)) (snd (snd atBase) 7)
  apply Conv.trans _ (Conv.symm .beta)
  exact convSub (s:=a) (t:=b) (by
    intro j
    match j with
    | 0 => exact .symm (.trans (.one .snd) .snd)
    | 1 => exact .symm (.trans (.one .snd) .fst)
    | 2 => exact .symm .fst
    | _+3 => exact .refl _) (h 7)

theorem decomposeTyped (Γ : Env) (n : Nat)
    (j : Judges (stage Γ n) (horns 5) (.univ n))
    (l : Judges (Context.source Γ n) (link lo X A W 6) (.univ n))
    (u : Judges (Context.source Γ n) (atCorner n lo X A W 6) (link lo X A W 6))
    (k : Judges (pairContext Γ n) (atBase 7) (Pullback.Standard.base 7))
    (s : Judges (pairContext Γ n) (part I lo X A W P 7) (disp 7))
    (b : Judges (stage Γ n) (Pullback.Standard.base 5) (.univ n))
    (d : Judges (stage Γ n) (displayed 5) ((Pullback.Standard.base 5).fn (.univ 0))) :
    Judges (stage Γ n) (decomp n 5) (arr horns displayedTotal 5) := by
  have a := Display.totalTyped b d
  have p := (a.wk (horns 5)).wk (link lo X A W 6)
  have t := ((d.wkFn (horns 5)).wkFn (link lo X A W 6)).applyFn k
  have m := Judges.pack p k (s.conv t back)
  exact .lam j ((Judges.lam l m).app u)
theorem decomposeTyped0 (Γ : Env) : Judges (stage Γ 0) (decomp 0 5) (arr horns displayedTotal 5) :=
  decomposeTyped Γ 0 (hornsTyped0 Γ) (Context.linkTyped0 Γ) (Context.cornerTyped0 Γ)
    (Context.baseTyped0 Γ) (Context.partTyped0 Γ)
    (Pullback.Standard.Variables.baseTyped0 Γ) (Pullback.Standard.Variables.displayTyped0 Γ)
theorem decomposeTyped1 (Γ : Env) : Judges (stage Γ 1) (decomp 1 5) (arr horns displayedTotal 5) :=
  decomposeTyped Γ 1 (hornsTyped1 Γ) (Context.linkTyped1 Γ) (Context.cornerTyped1 Γ)
    (Context.baseTyped1 Γ) (Context.partTyped1 Γ)
    (Pullback.Standard.Variables.baseTyped1 Γ) (Pullback.Standard.Variables.displayTyped1 Γ)
end Outer.Ordinary
end RSTT.FlatParameters.Derivation.Promotion.Rho
