import FlatParameters.SliceComparison
import FlatParameters.MarkedEdges
import FlatParameters.GluingInnerCut

namespace RSTT.FlatParameters.Derivation.FixedEdge
open TT TT.Form TT.Induction Disjunction LocalSelection
set_option maxRecDepth 39000
set_option maxHeartbeats 12500000

def source (a f : Form) := Form.sum (TT.dtriangle a) fun t => eq (TT.side t) f
def target (a f : Form) := Form.sum (TT.dsections a) fun g => eq (app g lo) (app f lo)
def forget (a f : Form) := lam (source a f) fun z =>
  let t := fst z
  let k := lam (TT.dsections a) fun s => app s lo
  let p := back 0 (app a lo) (app (TT.side t) lo) (app (TT.diag t) lo) (TT.common t)
  pair (target a f) (TT.diag t)
    (chain 0 (app a lo) (app (TT.diag t) lo) (app (TT.side t) lo) (app f lo) p (ap k (snd z)))
def fixedTest (a f : Form) := isEquiv (source a f) (target a f) (forget a f)
def fixedRule := all (arr I (U 0)) fun a => all (TT.dsections a) fun f =>
  arr (TT.localEdge a f) (fixedTest a f)
def localRule := all (arr I (U 0)) fun a => all (TT.dsections a) fun f =>
  arr (fixedTest a f) (TT.localEdge a f)

def S := LocalSelection.code LocalSelection.sections
def X := LocalSelection.code base
def P := LocalSelection.code evaluateAtZero
def T := LocalSelection.code LocalSelection.triangles
def R := LocalSelection.code restriction
def F := Script.free 1
def A := free 0
def Y := free 1
def rawSource := Slice.src S P T R F
def rawTarget := Slice.aim S P F
def rawMap := Factor.twice rawSource (Slice.res S P T R F) (Slice.front 0 S X P F)
def rawTest := (Slice.test 0 S X P T R F 2).raw
def rawLocal := (Selection.localAt S P T R F 2).raw

theorem srcBeta : Conv (rawSource 2).raw (source A Y 2) :=
  .bind (.refl _) (.trans .beta (.two (.trans (.one .beta) .fst) (.refl _)))
theorem tgtBeta : Conv (rawTarget 2).raw (target A Y 2) :=
  .bind (.refl _) (.two .beta .beta)
theorem edgeBeta : Conv rawLocal (TT.localEdge A Y 2) :=
  .bind (.refl _) (.bind (.two .beta .beta) (LocalSelection.contractCongr
    (.bind (.refl _) (.two (.refl _) (.pack
      (convWk (convWk (convWk (convWk boundBeta.symm)))) (.refl _)
      (.pack (.bind (.refl _) (.two .beta .beta)) (.refl _) (.refl _)))))))

def reverse (a x y e : Expr) :=
  let m := Expr.bind .lam a (.bind .lam (.two .ident (x.wk 0) (.var 0))
    (.two .ident (.var 1) ((x.wk 0).wk 0)))
  evaluate (evaluate (.two (.ind 0) a x) m (.one .refl x)) y e
def compose (a x y z e h : Expr) :=
  let m := Expr.bind .lam a (.bind .lam (.two .ident (y.wk 0) (.var 0))
    (.two .ident ((x.wk 0).wk 0) (.var 1)))
  evaluate (evaluate (.two (.ind 0) a y) m e) z h

theorem reverseCongr {a x x' y y' e e' : Expr}
    (i : Conv x x') (j : Conv y y') (q : Conv e e') :
    Conv (reverse a x y e) (reverse a x' y' e') :=
  .two (.two (.two (.two (.two (.refl _) i)
    (.bind (.refl _) (.bind (.two (convWk i) (.refl _))
      (.two (.refl _) (convWk (convWk i)))))) (.one i)) j) q
theorem composeCongr {a x x' y y' z z' e e' h h' : Expr}
    (i : Conv x x') (j : Conv y y') (k : Conv z z') (q : Conv e e') (m : Conv h h') :
    Conv (compose a x y z e h) (compose a x' y' z' e' h') :=
  .two (.two (.two (.two (.two (.refl _) j)
    (.bind (.refl _) (.bind (.two (convWk j) (.refl _))
      (.two (convWk (convWk i)) (.refl _))))) q) k) m

def z := free 2
def point := fst z
def rim := Script.fst (Script.app (Slice.res S P T R F) (Script.free 2))
theorem rimBeta : Conv (rim 3).raw (TT.sides A (TT.side point) (TT.diag point) (TT.common point) 3) :=
  .trans (.one .beta) (.trans .fst .beta)
theorem startBeta : Conv (Script.app P (Script.fst rim) 3).raw (app (TT.side point) lo 3) :=
  .trans .beta (.two (.trans (.one rimBeta) .fst) (.refl _))
theorem diagBeta : Conv (Script.fst (Script.snd rim) 3).raw (TT.diag point 3) :=
  .trans (.one (.trans (.one rimBeta) .snd)) .fst
theorem valueBeta : Conv (Script.app P (Script.fst (Script.snd rim)) 3).raw (app (TT.diag point) lo 3) :=
  .trans .beta (.two diagBeta (.refl _))
theorem cornerBeta : Conv (Script.snd (Script.snd rim) 3).raw (TT.common point 3) :=
  .trans (.one (.trans (.one rimBeta) .snd)) .snd

theorem mapBeta : Conv (rawMap 2).raw (forget A Y 2) := by
  apply Conv.bind srcBeta
  refine .trans .beta (.pack (convWk tgtBeta) diagBeta ?_)
  exact composeCongr (a:=base 3) valueBeta startBeta
    (show Conv (Script.app P F 3).raw (app Y lo 3) from .beta)
    (reverseCongr (a:=base 3) startBeta valueBeta cornerBeta)
    (show Conv (Script.ap P (Script.snd (Script.app (Slice.res S P T R F)
       (Script.free 2))) 3).raw (ap evaluateAtZero (snd z) 3) from
       .two (.refl _) (.trans (.one .beta) .snd))
theorem testBeta : Conv rawTest (fixedTest A Y 2) :=
  GluingHorn.mapCongr srcBeta tgtBeta mapBeta

end RSTT.FlatParameters.Derivation.FixedEdge
