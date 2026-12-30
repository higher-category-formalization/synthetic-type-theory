import FlatParameters.Glue36Boolean

/-! A dependent section over the Boolean endpoint map from its two given values. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap family glued)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

namespace A4
def sectionsType := params all fun s p i b e u => over i b e u (map s p i b e u)
def byCases := lam sideType fun law => params lam fun s p i b e u =>
  let m := map s p i b e u
  lam (arr i (U 0)) fun d => lam (app d b) fun v => lam (app d e) fun z =>
    let y := six law s p i b e u
    let q := lam (bool u) fun t => app d (app m t)
    let l := lam u fun t =>
      let n := app m (app (left p u) t)
      carry 0 i d b v n (back 0 i n b (app (fst y) t))
    let r := lam u fun t =>
      let n := app m (app (right p u) t)
      carry 0 i d e z n (back 0 i n e (app (snd y) t))
    fst (five s p u u q (pair (Other.sumData 0 p u u q) l r))
theorem sectionChecked : Every .empty (byCases 0) (arr sideType sectionsType 0) :=
  validate (by unfold accepts; decide +kernel)
def sectionOp := Expr.two .app (byCases 0) (sideBody 0)
theorem sectionReady : Every .empty sectionOp (sectionsType 0) :=
  sectionChecked.app sideChecked

def one := constant .unit
def twoPoints := bool one
def eliminate := constant (.sumElim 0)
def edge := map (Other.sumTerm 0) eliminate I lo hi one
def four := isEquiv (flat twoPoints) (flat I) (unary .mapFlat edge)
def sectionOver := six (fun _ => sectionOp) (Other.sumTerm 0) eliminate I lo hi one
theorem twoTyped (Γ : Env) : Judges Γ (twoPoints 0) (.univ 0) :=
  .sum (.basic .unit) (.basic .unit)
def scope :=
  ([free 2 4,free 2 3,U 0 2,U 0 1,coproduct 0 0] : List Expr).foldr
    (fun y u => Scope.bind u y) Scope.empty
theorem branchesReady : Every scope.env (branches (free 0) (free 2) (free 3) (free 4) (free 1) 5)
    (Other.sumData 0 (free 0) (free 1) (free 1) (const (bool (free 1)) (free 2)) 5) :=
  MarkedRows.Variables.checkOpen (σ:=scope) (by unfold MarkedRows.Variables.valid; decide +kernel)

theorem edgeTyped (Γ : Env) : Judges Γ (edge 0) (arr twoPoints I 0) := by
  have u := (Other.sumOperation Γ 0).app (.basic .unit)
  have v := (u.app (.basic .unit)).app (.lam (twoTyped Γ) (.basic .interval))
  let z := MarkedRows.fourArgs (eliminate 0) (one 0) (I 0) (lo 0)
  have h : SubOK scope.env Γ (Transpose.add z (hi 0)) := by
    unfold scope z MarkedRows.fourArgs
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact .basic .hi)
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact .basic .lo)
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact .basic .interval)
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact .basic .unit)
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact .basic (.sumElim 0))
    intro i t ρ e
    cases e.1
  have t := MarkedRows.fromOpen (σ:=scope) h branchesReady
  exact (v.app t).fst.conv ((twoTyped Γ).fn (.basic .interval)) (.bind (.refl _) .beta)
theorem fourTyped (Γ : Env) : Judges Γ (four 0) (.univ 0) :=
  invertibleTyped (.flat (twoTyped _)) (.flat (.basic .interval)) (.mapFlat (edgeTyped _))
theorem sectionTyped (Γ : Env) : Judges Γ (sectionOver 0) (over I lo hi one edge 0) := by
  have p : Judges Γ sectionOp (sectionsType 0) := sectionReady.closed 0 Γ
  have h : Judges Γ (Other.sumTerm 0 0) (Other.sumType 0 0) := Other.sumChecked.closed 0 Γ
  have t := ((p.app h).app (.basic (.sumElim 0))).app (.basic .interval)
  exact ((t.app (.basic .lo)).app (.basic .hi)).app (.basic .unit)

end A4

end RSTT.FlatParameters.Derivation.Glue36
