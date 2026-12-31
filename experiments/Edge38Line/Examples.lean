import FlatParameters.Edge38Forward

/-! Use the comparison on a cylinder and on the constant family at each category. -/
open RSTT RSTT.TT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open RelativeGluing (Product)
variable {Γ : Env} {x : Expr}

example (hx : Judges Γ x (.univ 1)) :
    (∃ p, Judges Γ p (FlatParameters.invertible (x.fn TT.cat.power) (Diagram38.input x) (Edge38.uncurry x))) ∧
    (∃ p, Judges Γ p (.two .ident (Edge38.forward x)
      (FlatParameters.post x TT.cat.power Edge38.read))) :=
  ⟨Edge38.invertibleUncurry hx, Edge38.forwardEq hx⟩

example {a : Expr} (ha : Judges Γ a TT.cat) :
    let d := Expr.bind .lam (Product TT.cat) (.one .fst (.var 0))
    Judges Γ d (Diagram38.input TT.cat) ∧
    Judges Γ (Edge38.line TT.cat d a) TT.cat.power ∧
    Conv (.two .app (.one .fst (.two .app (Diagram38.map TT.cat) d)) a)
      (.two .app Edge38.read (.bind .lam (.basic .interval) (a.wk 0))) := by
  intro d
  have z := Judges.here (Γ:=Γ) (a:=Product TT.cat)
  have f : Judges Γ d (Diagram38.input TT.cat) :=
    .lam (RelativeGluing.productTyped (Categories.categoryTyped Γ)) z.fst
  have h : Judges Γ (Edge38.line TT.cat d a) TT.cat.power :=
    Edge38.lineTyped (Categories.categoryTyped Γ) f ha
  refine ⟨f, h, (Edge38.recover _ _ _).trans (.two (.refl _) (.bind (.refl _) ?_))⟩
  rw [wk_subst (Edge38.direct _ _),Edge38.sub_direct,← wk_subst,← wk_subst]
  exact .trans .beta (.trans (.one (Edge38.directBeta _ _ _)) .fst)

#print axioms Edge38.invertibleUncurry
#print axioms Edge38.forwardEq
