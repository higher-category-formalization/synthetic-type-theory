import FlatParameters.RelativeGlueAssembly

/-! Specialization to the actual horn inclusion. -/
namespace RSTT.FlatParameters.Derivation.RelativeGluing
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 26000
set_option maxHeartbeats 5200000

def edgeTest := ortho TT.horn TT.simplex TT.incl
def atHorn (v : Expr) := Expr.two .app (evaluate v (TT.horn 0) (TT.simplex 0)) (TT.incl 0)
def sumHorn := sumRule TT.simplex GluingHorn.hornCode
def fiberHorn := fiberRule TT.simplex GluingHorn.hornCode

theorem onHorn : Conv (edgeTest 0) Triangle.hornTest := by
  apply Conv.bind (.refl _)
  let d := free 0
  let t := all TT.simplex (app d)
  have h : Conv (all TT.horn (app (slice TT.horn TT.incl d)) 1)
      (all TT.horn (fun i => app d (fst i)) 1) :=
    .bind (.refl _) (.trans .beta (.two (.refl _) .beta))
  have m : Conv (lam t (slice TT.horn TT.incl) 1)
      (lam t (fun f => lam TT.horn fun i => app f (fst i)) 1) :=
    .bind (.refl _) (.bind (.refl _) (.two (.refl _) .beta))
  exact GluingHorn.mapCongr (.refl (t 1)) h m

theorem sumHornBeta : Conv (sumRule TT.simplex edgeTest 0) (sumHorn 0) := by
  iterate 2 apply Conv.bind (.refl _)
  exact .bind (.two onHorn (.refl _)) (.bind (.bind (.refl _) (.two onHorn (.refl _)))
    (.two onHorn (.refl _)))

theorem fiberHornBeta : Conv (fiberRule TT.simplex edgeTest 0) (fiberHorn 0) := by
  iterate 3 apply Conv.bind (.refl _)
  exact .bind (.two onHorn (.refl _)) (.bind (.two onHorn (.refl _))
    (.bind (.refl _) (.two onHorn (.refl _))))

theorem sumHornTyped (Γ : Env) :
    Judges Γ (atHorn displayTotal) (sumHorn 0) := by
  have h : Judges Γ (TT.horn 0) (.univ 0) := closed (TT.checked 85 rfl) Γ
  have j : Judges Γ (TT.incl 0) ((TT.horn 0).fn (TT.simplex 0)) := closed TT.horns Γ
  have k : Judges Γ (atHorn displayTotal) (sumRule TT.simplex edgeTest 0) :=
    (((sumAtTyped Γ).app h).app (Triangle.shapeTyped Γ)).app j
  exact k.conv (i:=1) (closed (TT.checked 165 (by decide +kernel)) Γ) sumHornBeta

theorem fiberHornTyped {Γ : Env} {p : Expr} (hp : Judges Γ p (relativePaths 0)) :
    Judges Γ (atHorn (useFibers p)) (fiberHorn 0) := by
  have h : Judges Γ (TT.horn 0) (.univ 0) := closed (TT.checked 85 rfl) Γ
  have j : Judges Γ (TT.incl 0) ((TT.horn 0).fn (TT.simplex 0)) := closed TT.horns Γ
  have k : Judges Γ (atHorn (useFibers p)) (fiberRule TT.simplex edgeTest 0) :=
    (((useFibersTyped hp).app h).app (Triangle.shapeTyped Γ)).app j
  exact k.conv (i:=1) (closed (TT.checked 165 (by decide +kernel)) Γ) fiberHornBeta

end RSTT.FlatParameters.Derivation.RelativeGluing
