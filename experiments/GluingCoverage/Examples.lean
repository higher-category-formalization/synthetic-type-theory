import FlatParameters.GluingDenseInner

open RSTT RSTT.FlatParameters RSTT.FlatParameters.Derivation.GluingHorn
open TT TT.Form

example : LocalCut.localUnary =
    (all (arr I I) fun f => all I fun i => all (U 0) fun d =>
      arr (simplicial d) (localAt (twoBounds meet i (app f i) (app f hi)) d)) := rfl

example {Γ : Env} {v p : Expr} (h : Judges Γ v (LocalCut.localUnary 0))
    (u : Judges Γ p TT.cat) :
    Judges Γ (Directed.localInnerProof p v)
      (Categories.inner (Directed.product (.one .fst p)) (Directed.familyOn (.one .fst p))) :=
  Directed.localPointInner u h

example {Γ : Env} {v : Expr} (h : Judges Γ v (LocalCut.localUnary 0)) :
    Judges Γ (LocalCut.inner v) (innerCut 0) :=
  LocalCut.innerTyped h
