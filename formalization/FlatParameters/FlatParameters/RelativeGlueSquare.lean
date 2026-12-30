import FlatParameters.RelativeGlueFamilies

/-! Read the triangle result in the square presentation used by
`Categories.four`. The change of test restricts a square along
(row,column) and uses only β on the resulting composite. -/
namespace RSTT.FlatParameters.Derivation.RelativeGluing
open TT
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
variable {Γ : Env} {x f g h u v : Expr}

def diagonal := Expr.bind .lam Triangle.shape (evaluate (.var 1)
  (.two .app Triangle.row (.var 0)) (.two .app Triangle.column (.var 0)))

theorem diagonalTyped (Γ : Env) (x : Expr) :
    Judges (Γ.bind x.power.power) diagonal (Triangle.shape.fn (x.wk 0)) := by
  have z := Judges.here (Γ:=Γ) (a:=x.power.power)
  simp only [wk_power] at z
  have t := Triangle.topShape (Γ.bind x.power.power)
  have y := (z.wkFn Triangle.shape).applyFn ((Triangle.rowTyped _).applyFn t)
  rw [wk_power] at y
  exact .lam (Triangle.shapeTyped _) (y.applyFn ((Triangle.columnTyped _).applyFn t))

theorem restrictSquare (hx : Judges Γ x (.univ 1)) (hf : Judges Γ f (x.fn (.univ 0)))
    (hu : Judges Γ u (Triangle.inner x f)) :
    ∃ w, Judges Γ w (Categories.inner x f) := by
  have a := hu.wk x.power.power
  unfold Triangle.inner at a
  simp only [wk_subst,Triangle.sub_allTriangles,constSub _ (Triangle.hornTestTyped .empty)] at a
  simp only [← wk_subst] at a
  have b := a.app (diagonalTyped Γ x)
  rw [← sub_replace,sub,sub_after,Triangle.sub_shape,sub_replace,Expr.sub_wk,
    sub_replace,Expr.sub_wk] at b
  have c := Judges.lam hx.power.power b
  refine ⟨_, (c.conv (Triangle.fromSquaresTyped hx hf) ?_).conv
    (Categories.innerTyped hx hf) (Triangle.inputComparison _ _).symm⟩
  apply Conv.bind (.refl _)
  rw [Expr.closed_wk _ 0 (Triangle.hornTestTyped .empty).scope]
  exact .two (.refl _) (.bind (.refl _) (.two (.refl _) .beta))

theorem makePair {a b : Expr} (ht : Judges Γ (Products.pairOf a b) (.univ 1))
    (hu : Judges Γ u a) (hv : Judges Γ v b) :
    Judges Γ (.pack (Products.pairOf a b) u v) (Products.pairOf a b) :=
  .pack ht hu (by rw [Expr.sub_wk]; exact hv)

theorem forgetLifts (hx : Judges Γ x (.univ 1)) (hf : Judges Γ f (x.fn (.univ 0)))
    (hu : Judges Γ u (Categories.four x f)) : ∃ w, Judges Γ w (Tests x f) := by
  have r := Categories.tailTyped hu
  have s := Triangle.promoteTyped hx hf (Categories.tailTyped r).fst
  exact ⟨_, makePair (testsTyped hx hf) hu.fst (makePair
    (Products.pairTyped (Categories.pointRezkTyped hx hf) (innerFormed hx hf)) r.fst s)⟩

theorem fromFamilies (sep : Detection.SeparatesAt 1 (fun Δ x => ∃ t, Judges Δ t x))
    (c : Probes.Comparison.Units Γ) (b : Probes.Descent.checks c)
    (hx : Judges Γ x (.univ 1)) (hf : Judges Γ f (x.fn (.univ 0)))
    (hg : Judges Γ g (x.fn (.univ 0))) (hh : Judges Γ h (Map x f g))
    (hu : Judges Γ u (Categories.four x f)) (hv : Judges Γ v (Categories.four x g)) :
    ∃ w, Judges Γ w (Tests (Product x) (Glue x f g h)) := by
  obtain ⟨_,he⟩ := (fromTests sep c b).2
  obtain ⟨_,hs⟩ := forgetLifts hx hf hu
  obtain ⟨_,ht⟩ := forgetLifts hx hg hv
  exact applyTo he hx hf hg hh hs ht

theorem squareInner (sep : Detection.SeparatesAt 1 (fun Δ x => ∃ t, Judges Δ t x))
    (c : Probes.Comparison.Units Γ) (b : Probes.Descent.checks c)
    (hx : Judges Γ x (.univ 1)) (hf : Judges Γ f (x.fn (.univ 0)))
    (hg : Judges Γ g (x.fn (.univ 0))) (hh : Judges Γ h (Map x f g))
    (hu : Judges Γ u (Categories.four x f)) (hv : Judges Γ v (Categories.four x g)) :
    ∃ w, Judges Γ w (Categories.inner (Product x) (Glue x f g h)) := by
  obtain ⟨_,ht⟩ := fromFamilies sep c b hx hf hg hh hu hv
  exact restrictSquare (productTyped hx) (glueTyped hx hf hg hh) (Categories.tailTyped (Categories.tailTyped ht))

end RSTT.FlatParameters.Derivation.RelativeGluing
