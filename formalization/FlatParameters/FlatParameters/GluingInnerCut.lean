import FlatParameters.GluingEstimatesAt

/-! Convert to the original horn and the original dependent test. -/

namespace RSTT.FlatParameters.Derivation.GluingHorn
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 20000
set_option maxHeartbeats 3400000

def restrict (k d : Form) :=
  lam TT.simplex fun t => arr (eq (two k (fst t) (fst (snd t))) lo) (app d t)

def hornOn (d : Form) := app (lam (arr TT.simplex (U 0)) Triangle.innerOn) d
def innerCut := all (op I) fun k => all (arr TT.simplex (U 0)) fun d =>
  arr (all TT.simplex fun t => TT.simplicial (app d t))
    (arr (hornOn d) (hornOn (restrict k d)))

theorem innerCutTyped (Γ : Env) : Judges Γ (innerCut 0) (.univ 1) :=
  closed (TT.checked 150 (by decide +kernel)) Γ

theorem mapCongr {a a' b b' f f' : Expr} (u : Conv a a') (v : Conv b b') (w : Conv f f') :
    Conv (invertible a b f) (invertible a' b' f') := by
  have c : Conv (FlatParameters.fiber (a.wk 0) (f.wk 0) (.var 0))
      (FlatParameters.fiber (a'.wk 0) (f'.wk 0) (.var 0)) :=
    .bind (convWk u) (.two (.two (convWk (convWk w)) (.refl _)) (.refl _))
  exact .bind v (.bind c (.bind (convWk c) (.refl _)))

def test (h d : Form) := orthogonal TT.simplex h d

theorem faceBeta : Conv (total TT.simplex (face I lo hi meet) 0) (TT.horn 0) :=
  .bind (.refl _) .beta

theorem firstBeta : Conv (test (face I lo hi meet) (free 1) 3) (hornOn (free 1) 3) := by
  let d := free 1
  let a := flatAt TT.simplex d 3
  have c : Conv (rim TT.simplex (face I lo hi meet) d 3)
      (all TT.horn (fun t => app d (fst t)) 3) := .bind faceBeta (.refl _)
  have p : Conv (restr TT.simplex (face I lo hi meet) d 3)
      (lam (flatAt TT.simplex d) (fun f => lam TT.horn fun t => app f (fst t)) 3) :=
    .bind (.refl _) (.bind faceBeta (.refl _))
  exact .trans (mapCongr (.refl a) c p) (.symm .beta)

def rawFamily := cutAt TT.simplex (zero TT.simplex lo (along I meet (free 0))) (free 1)
def givenFamily := restrict (free 0) (free 1)

theorem familyBeta : Conv (rawFamily 5) (givenFamily 5) :=
  .bind (.refl _) (.bind (.trans .beta (.two .beta (.refl _))) (.refl _))

theorem nextBeta : Conv (test (face I lo hi meet) rawFamily 4) (hornOn givenFamily 4) := by
  have a : Conv (flatAt TT.simplex rawFamily 4) (flatAt TT.simplex givenFamily 4) :=
    .bind (.refl _) (.two familyBeta (.refl _))
  have c : Conv (rim TT.simplex (face I lo hi meet) rawFamily 4)
      (all TT.horn (fun t => app givenFamily (fst t)) 4) :=
    .bind faceBeta (.two familyBeta (.refl _))
  have p : Conv (restr TT.simplex (face I lo hi meet) rawFamily 4)
      (lam (flatAt TT.simplex givenFamily) (fun f => lam TT.horn fun t => app f (fst t)) 4) :=
    .bind a (.bind faceBeta (.refl _))
  exact .trans (mapCongr a c p) (.symm .beta)

theorem rawBeta : Conv (rawRule 0) (innerCut 0) :=
  .bind (.refl _) (.bind (.refl _) (.bind (.refl _) (.bind firstBeta nextBeta)))

theorem cutSquareTyped {Γ : Env} {v : Expr} (hv : Judges Γ v (unary 0)) :
    Judges Γ (cutSquare v) (innerCut 0) :=
  (rawTyped hv).conv (innerCutTyped Γ) rawBeta

end RSTT.FlatParameters.Derivation.GluingHorn
