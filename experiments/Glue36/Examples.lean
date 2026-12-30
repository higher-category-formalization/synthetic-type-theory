import FlatParameters.Glue36Endpoints
import FlatParameters.Glue36Flat

/-! Two uses of Lemma 36 at interval base, and the A4 criterion above a large base. -/
namespace RSTT.FlatParameters.Derivation.Glue36.Client
open TT TT.Form
open RelativeGluing (product familyMap Product Map)

def onSquare := all (arr (product I I) (U 0)) fun a => all (Transport35.allLines I a) fun w =>
  familyMap (product I I) a (bundle I a w)
example (Γ : Env) : Judges Γ (.two .app (gluing 0 0) (I 0)) (onSquare 0) :=
  (gluingTyped Γ 0).app (.basic .interval)

open Open
example (Γ : Env) {s r : Expr} (hs : Judges (Open.point Γ 1) s (topTest 4))
    (hr : Judges (Open.point Γ 1) r (complete 4)) :
    ∃ l h, Judges (Open.point Γ 1) l (literal lo 4) ∧ Judges (Open.point Γ 1) h (literal hi 4) :=
  ⟨_,_,Open.atZero Γ 1,Open.atOne hs hr⟩

example {Γ : Env} {x a b f l h e : Expr} (he : Judges Γ e (A4.four 0))
    (hx : Judges (Γ.lock .flat) x (.univ 1))
    (ha : Judges (Γ.lock .flat) a ((Product x).fn (.univ 0)))
    (hb : Judges (Γ.lock .flat) b ((Product x).fn (.univ 0)))
    (hf : Judges (Γ.lock .flat) f (Map (Product x) a b))
    (hl : Judges Γ l (A4.axis x a b f false)) (hh : Judges Γ h (A4.axis x a b f true)) :
    ∃ t, Judges Γ t (TotalContraction.pointwise (Product x) a b f) :=
  A4.pointwiseOfEnds (by decide) he hx ha hb hf hl hh

end RSTT.FlatParameters.Derivation.Glue36.Client
