import FlatParameters.Diagram38Hom

open RSTT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open TT LICS.Mode
open Diagram38 Diagram38.Projection
open Diagram38.Interval (X)

namespace FixedEndpoints

variable {Γ : Env} {a b p : Expr}

example (ht : Judges Γ p (Reverse.conclusion X)) :
    ∃ t, Judges Γ t (FlatParameters.invertible (.one .flat TT.cat.power)
      (.one .flat (target X))
      (.one .mapFlat (after TT.cat.power (Diagram38.map X) (Interval.project TT.cat)))) :=
  projected ht

example (d : Expr) : Conv (twice (Fibers.q X) frame d)
    (Fibers.pair X (fixed (.two .app d (.basic .lo))) (fixed (.two .app d (.basic .hi)))) :=
  .trans (endsOfFrame d) (.trans (afterBeta _ _ _ _)
    (.trans (.two (.refl _) (evalBeta d)) (pairConstBeta _ _)))

example (ht : Judges Γ p (Reverse.conclusion X)) (ha : Judges (Γ.lock flat) a TT.cat)
    (hb : Judges (Γ.lock flat) b TT.cat) :
    ∃ t, Judges Γ t (equivType (.one .flat (fiber TT.cat.power Projection.eval
      (.pack (Products.pairOf TT.cat TT.cat) a b)))
      (.one .flat (fiber (target X) (Fibers.q X) (Fibers.pair X
        (.two .app (Interval.constant TT.cat) a) (.two .app (Interval.constant TT.cat) b))))) :=
  Projection.hom ht ha hb

end FixedEndpoints
