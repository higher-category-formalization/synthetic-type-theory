import FlatParameters.MarkedOpenProjection

/-! Form the pulled-back target and the fiberwise first projection independently of lift preservation. -/
namespace RSTT.FlatParameters.Derivation.MarkedRows
open TT TT.Form TT.Induction Disjunction
open GlueLift (atLines decoratedOn projections ordinate bindTests markMap)
open RelativeGluing (atEach graph product family glued)
open GluingHorn (mapTo)
set_option maxRecDepth 32000
set_option maxHeartbeats 5900000


open RelativeGluing (Map Product Glue Tests productTyped glueTyped atFirst eqZero)
variable {Γ : Env} {x f g h : Expr} {n : Nat}

theorem bodyBeta (a b : Expr) : Conv (Display.eval (.bind .lam a b)) b := by
  rw [Display.eval,← rename_succ,rename]
  refine .trans .beta ?_
  have d : replaceAt 0 (.var 0) ∘ up Nat.succ = Expr.var := by
    funext m; cases m <;> simp [Function.comp_apply, up, replaceAt]
  rw [← sub_replace,ren_sub,d,sub_id]
  exact .refl _

theorem fstPoint (Γ : Env) (x : Expr) :
    Judges (Γ.bind (Product x)) (.var 0) (Product (x.wk 0)) := by
  have t := Judges.here (Γ:=Γ) (a:=Product x)
  simp only [wk_subst,RelativeGluing.sub_Product] at t
  simpa only [wk_subst] using t

theorem pulledTyped (hx : Judges Γ x (.univ n)) (hg : Judges Γ g (x.fn (.univ 0))) :
    Judges Γ (pulled x g) ((Product x).fn (.univ 0)) :=
  .lam (productTyped hx) ((hg.wkFn _).applyFn (fstPoint Γ x).fst)

theorem glAtTyped (x : Expr) (hf : Judges Γ f (x.fn (.univ 0)))
    (hg : Judges Γ g (x.fn (.univ 0))) (hh : Judges Γ h (Map x f g)) :
    Judges (Γ.bind (Product x)) (glAt f g h) (.univ 0) := by
  let a := Product x
  have z := fstPoint Γ x
  have q : Judges (Γ.bind a) eqZero (.univ 0) := .ident (.basic .interval) z.snd (.basic .lo)
  have j : Judges (Γ.bind a) (h.wk 0) (Map (x.wk 0) (f.wk 0) (g.wk 0)) := by
    simpa only [wk_subst,RelativeGluing.sub_Map,Env.bind] using hh.wk a
  have r := RelativeGluing.mapping j z.fst
  have s := (hf.wkFn a).applyFn z.fst
  have t := (hg.wkFn a).applyFn z.fst
  exact .sigma t ((q.wk _).fn (fiberTyped (s.wk _) (t.wk _) (r.wkFn _) .here))

theorem projectTyped (hx : Judges Γ x (.univ n)) (hf : Judges Γ f (x.fn (.univ 0)))
    (hg : Judges Γ g (x.fn (.univ 0))) (hh : Judges Γ h (Map x f g)) :
    Judges Γ (project x f g h) (Map (Product x) (Glue x f g h) (pulled x g)) := by
  have t := glAtTyped x hf hg hh
  have z := Judges.here (Γ:=Γ.bind (Product x)) (a:=glAt f g h)
  have k : Judges (Γ.bind (Product x)) (.bind .lam (glAt f g h) (.one .fst (.var 0)))
      ((glAt f g h).fn (atFirst g)) := .lam t z.fst
  have d := (Display.evalTyped (glueTyped hx hf hg hh)).fn (Display.evalTyped (pulledTyped hx hg))
  exact .lam (productTyped hx) (k.conv d (.symm (.bind (bodyBeta _ _) (convWk (bodyBeta _ _)))))


end RSTT.FlatParameters.Derivation.MarkedRows
