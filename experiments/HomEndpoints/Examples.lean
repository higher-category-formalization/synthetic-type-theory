import FlatParameters.Diagram38Separate

open RSTT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open TT LICS.Mode

namespace EndpointExample
variable {Γ : Env} {x a b p : Expr} {n : Nat}

example (hx : Judges Γ x (.univ n)) (ha : Judges Γ a x) (hb : Judges Γ b x) :
    Judges Γ (HomEndpoints.comparison n x a b)
      (equivType (fiber x.power (HomEndpoints.eval x) (.pack (Products.pairOf x x) a b))
        (.bind .sigma x.power
          (Products.pairOf (.two .ident (.two .app (.var 0) (.basic .lo)) (a.wk 0))
            (.two .ident (.two .app (.var 0) (.basic .hi)) (b.wk 0))))) :=
  HomEndpoints.comparisonTyped hx ha hb

example (ha : Judges Γ a TT.cat) (hb : Judges Γ b TT.cat) :
    Judges Γ (HomEndpoints.comparison 1 TT.cat a b)
      (equivType (Diagram38.Projection.Hom a b) (HomEndpoints.separate TT.cat a b)) :=
  Diagram38.Projection.separateTyped ha hb

example (ht : Judges Γ p (Diagram38.Reverse.conclusion Diagram38.Interval.X))
    (ha : Judges (Γ.lock flat) a TT.cat) (hb : Judges (Γ.lock flat) b TT.cat) :
    ∃ t, Judges Γ t (equivType (.one .flat (HomEndpoints.separate TT.cat a b))
      (.one .flat (Diagram38.Projection.diagrams a b))) :=
  Diagram38.Projection.separateHom ht ha hb

end EndpointExample
