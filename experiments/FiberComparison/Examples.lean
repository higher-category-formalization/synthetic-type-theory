import FlatParameters

/-! Clients of the general square and the Axiom 8 application. -/
namespace RSTT.FlatParameters.SquareTests
open TT LICS.Mode
variable {Γ : Env} {a b c u f h v w t p e y d q : Expr} {i j k l : Nat}

example (ha : Judges Γ a (.univ i)) (hb : Judges Γ b (.univ j)) (hc : Judges Γ c (.univ k))
    (hu : Judges Γ u (.univ l)) (hf : Judges Γ f (a.fn b)) (hh : Judges Γ h (c.fn u))
    (hv : Judges Γ v (a.fn c)) (hw : Judges Γ w (b.fn u))
    (ht : Judges Γ t (invertible a c v)) (hp : Judges Γ p (invertible b u w))
    (he : Judges Γ e (FiberComparison.commutes a f h v w))
    (hy : Judges Γ y b) (hd : Judges Γ d u) (hq : Judges Γ q (.two .ident (.two .app w y) d)) :
    Judges Γ (FiberComparison.comparison i j k l a b c u f h v w t p e y d q)
      (equivType (fiber a f y) (fiber c h d)) :=
  FiberComparison.comparisonTyped ha hb hc hu hf hh hv hw ht hp he hy hd hq

example (hd : Judges (Γ.lock flat) d (.univ i)) (hy : Judges (Γ.lock flat) y (.univ j))
    (hf : Judges (Γ.lock flat) f (d.fn y.power)) (ha : Judges (Γ.lock flat) a (.univ k))
    (hh : Judges (Γ.lock flat) h (a.fn y)) :
    Judges Γ (Transpose.comparison i j k a y d f h)
      (equivType (.one .flat
        (fiber (a.fn (.one .repr d)) (postR a d y.power f) (after a (unitAt y) h)))
        (.one .flat (fiber (a.power.fn d) (postPower a d f) (powMap a h)))) :=
  Transpose.comparisonTyped hd hy hf ha hh

end RSTT.FlatParameters.SquareTests

namespace RSTT.FlatParameters.SquareTests
open TT LICS.Mode
variable {Γ : Env} {x y a b p e h d f u v s t : Expr} {i j k m n : Nat}

example (ha : Judges (Γ.lock flat) a (.univ i)) (hb : Judges (Γ.lock flat) b (.univ j))
    (he : Judges (Γ.lock flat) e (equivType a b)) :
    Judges Γ (FlatEquiv.map i j a b e) (equivType (.one .flat a) (.one .flat b)) :=
  FlatEquiv.mapTyped ha hb he

example (hd : Judges (Γ.lock flat) d (.univ i)) (hy : Judges (Γ.lock flat) y (.univ j))
    (hf : Judges (Γ.lock flat) f (d.fn y.power)) (hx : Judges (Γ.lock flat) x (.univ k))
    (hh : Judges (Γ.lock flat) h (x.fn y)) (hu : Judges (Γ.lock flat) u (.univ m))
    (hv : Judges (Γ.lock flat) v (.univ n))
    (hs : Judges (Γ.lock flat) s (equivType u (Transpose.upperFiber x y d f h)))
    (ht : Judges (Γ.lock flat) t (equivType v (Transpose.lowerFiber x d f h))) :
    Judges Γ (Transpose.sections i j k m n x y d f h u v s t) (equivType (.one .flat u) (.one .flat v)) :=
  Transpose.sectionsTyped hd hy hf hx hh hu hv hs ht

example (hx : Judges Γ x (.univ i)) (hy : Judges Γ y (.univ i))
    (hp : Judges Γ p (y.power.fn (.univ i))) (hh : Judges Γ h (x.fn y)) :
    Judges Γ (Display.comparison i x.power y.power p (powMap x h))
      (equivType (Display.indexed x.power y.power p (powMap x h))
        (.bind .pi x.power (.two .app (p.wk 0) (after (.basic .interval) (h.wk 0) (.var 0))))) :=
  Display.poweredComparison hx hy hp hh
end RSTT.FlatParameters.SquareTests
