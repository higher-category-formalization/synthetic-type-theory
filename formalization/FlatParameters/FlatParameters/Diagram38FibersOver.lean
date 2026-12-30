import FlatParameters.CanonicalFlat
import FlatParameters.FiberComparison.SquareComparison

/-! Restrict an equivalence over a base using a pointwise triangle of paths. -/
namespace RSTT.FlatParameters.Derivation.Diagram38.Fibers
open TT
open LICS.Mode
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

variable {Γ : Env} {a b c f g k t e y : Expr} {i j l : Nat}

def over (i j l : Nat) (a b c f g k t e y : Expr) :=
  let u := Equiv.identity l c
  FiberComparison.comparison i l j l a c b c f g k (.one .fst u)
    t (.one .snd u) e y y (.one .refl y)

theorem ordinary (ha : Judges Γ a (.univ i)) (hb : Judges Γ b (.univ j))
    (hc : Judges Γ c (.univ l)) (hf : Judges Γ f (a.fn c)) (hg : Judges Γ g (b.fn c))
    (hk : Judges Γ k (a.fn b)) (ht : Judges Γ t (invertible a b k))
    (he : Judges Γ e (Specified.commutes a f g k)) (hy : Judges Γ y c) :
    Judges Γ (over i j l a b c f g k t e y) (equivType (fiber a f y) (fiber b g y)) := by
  have hi := Equiv.identityTyped hc
  have hw := hi.fst
  have d := Judges.ident (hc.wk a)
    ((hg.wkFn a).applyFn ((hk.wkFn a).applyFn .here))
    ((hw.wkFn a).applyFn ((hf.wkFn a).applyFn .here))
  have u : Judges Γ e (FiberComparison.commutes a f g k (.one .fst (Equiv.identity l c))) :=
    he.conv (Judges.pi ha d)
      (.bind (.refl _) (.two (.refl _) (.symm (.trans (.two .fst (.refl _)) .beta))))
  have q := (Judges.refl hy).conv (Judges.ident hc (hw.applyFn hy) hy)
    (.two (.symm (.trans (.two .fst (.refl _)) .beta)) (.refl _))
  exact FiberComparison.comparisonTyped ha hc hb hc hf hg hk hw ht (equivProof hi) u hy hy q

end RSTT.FlatParameters.Derivation.Diagram38.Fibers
