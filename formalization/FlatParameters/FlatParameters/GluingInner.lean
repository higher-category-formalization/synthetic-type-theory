import FlatParameters.GluingDecoder

/-! The inner test for gluing over (C → Cat) × I, conditional only
on the endpoint inequalities for endomaps of the interval. -/

namespace RSTT.FlatParameters.Directed
open TT Categories Derivation.GluingHorn
set_option maxRecDepth 24000
set_option maxHeartbeats 3400000

theorem combinedCongr (c i : Expr) {p q : Expr} (h : Conv p q) :
    Conv (combined c p i) (combined c q i) := by
  have u : Conv (Display.total (c.wk 0) (p.wk 0)) (Display.total (c.wk 0) (q.wk 0)) :=
    .bind (.refl _) (.two (convWk (convWk h)) (.refl _))
  have r : Conv (Display.fst (c.wk 0) (p.wk 0)) (Display.fst (c.wk 0) (q.wk 0)) :=
    .bind u (.refl _)
  have k : Conv (Display.over (c.wk 0) (p.wk 0) (.var 0))
      (Display.over (c.wk 0) (q.wk 0) (.var 0)) :=
    .bind u (.two (.two (convWk r) (.refl _)) (.refl _))
  exact .bind (.refl _) (.bind (.refl _) (convWk k))

theorem codeBeta (c d : Expr) : Conv (overDiagram TT.objects c d) (decoded c d) := by
  unfold overDiagram
  rw [Expr.constant_wk (objectsTyped .empty).scope]
  exact .bind (.refl _) .beta

theorem diagramBeta (c : Expr) : Conv (byDiagram TT.cat TT.objects c) (familyOn c) := by
  unfold byDiagram
  rw [Expr.constant_wk (objectsTyped .empty).scope]
  exact .bind (.refl _) ((combinedCongr _ _ (codeBeta _ _)).trans (combinedBeta _ _ _))

theorem fromSquaresBeta (c : Expr) :
    Conv (squaresAt TT.cat TT.objects c)
      (Triangle.fromSquares (product c) (familyOn c) Triangle.hornTest) :=
  .bind (.refl _) (.two (.refl _)
    (.bind (.refl _) (.two (convWk (convWk (diagramBeta c))) (.refl _))))

variable {Γ : Env} {v c p : Expr}

def useAt (v c : Expr) := Expr.two .app (fromCodes v) c
theorem useAtTyped (hv : Judges Γ v (unary 0)) (hc : Judges Γ c U) :
    Judges Γ (useAt v c)
      ((Expr.two .app Realization.segalCode c).fn (squaresAt TT.cat TT.objects c)) := by
  have h := (fromCodesTyped hv).app hc
  rw [← sub_replace,sub_fn,sub_squaresAt,sub_replace,sub_replace,Expr.sub_wk,sub_replace,
    Expr.sub_wk,sub_replace,Expr.subst,Expr.subst] at h
  rw [← sub_replace,constSub _ (Realization.codeTyped .empty)] at h
  exact h

def pointSegal (p : Expr) := Expr.two .app (Realization.inferAt TT.cat Triangle.universal) p
theorem pointSegalTyped (hp : Judges Γ p TT.cat) :
    Judges Γ (pointSegal p) (.two .app Realization.segalCode (.one .fst p)) := by
  have h := Realization.inferTyped (categoryTyped Γ) (objectsTyped Γ) (Triangle.universalTyped Γ)
  exact (Display.sectionAt h hp).conv ((Realization.codeTyped Γ).applyFn (.fst hp))
    (.two (.refl _) .beta)

def innerProof (p v : Expr) := Expr.two .app (useAt v (.one .fst p)) (pointSegal p)

theorem pointInner (hp : Judges Γ p TT.cat) (hv : Judges Γ v (unary 0)) :
    Judges Γ (innerProof p v)
      (Categories.inner (product (.one .fst p)) (familyOn (.one .fst p))) := by
  have k := (useAtTyped hv (.fst hp)).applyFn (pointSegalTyped hp)
  have t := innerTyped (productTyped (.fst hp)) (familyOnTyped (.fst hp))
  exact k.conv t ((fromSquaresBeta _).trans (Triangle.inputComparison _ _).symm)

end RSTT.FlatParameters.Directed
