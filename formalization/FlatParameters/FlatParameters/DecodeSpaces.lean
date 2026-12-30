import FlatParameters.SpaceClassifier

/-! Covariance of the actual projection. Its name over the space
code is the identity function, with the typed Πη path. -/
namespace RSTT.FlatParameters.Space
open TT
set_option maxRecDepth 8000

def own := Expr.pack (names codes decode) (Canonical.idFn codes) (.one .eta decode)

theorem etaComposition (a f : Expr) :
    Conv (.two .app (post a a f) (Canonical.idFn a))
      (.bind .lam a (.two .app (f.wk 0) (.var 0))) := by
  apply Conv.trans (postBeta _ _ _ _)
  exact .bind (.refl _) (.two (.refl _) .beta)

theorem ownTyped (Γ : Env) : Judges Γ own (names codes decode) := by
  have u := universeTyped Γ
  have e := decodeTyped Γ
  have ident := Canonical.idTyped u
  have r := (u.post u e).applyFn ident
  have q := (Judges.piEta e).conv (Judges.ident (u.fn (.typeU 0)) r e)
    (.two (etaComposition _ _).symm (.refl _))
  refine Judges.pack (namesTyped u e) ident ?_
  rw [Expr.subst,Expr.subst,Expr.sub_wk,Expr.sub_wk]
  exact q

def decodeCovariance :=
  Expr.one .out (.two .app (.one .fst (classify codes decode)) (.one .introFlat own))

theorem decoder (Γ : Env) : Judges Γ decodeCovariance (covariant codes decode) := by
  have e := classifyTyped (universeTyped (Γ.lock .flat)) (decodeTyped _)
  exact .out ((Judges.fst e).applyFn (.introFlat (ownTyped _)))

end RSTT.FlatParameters.Space
