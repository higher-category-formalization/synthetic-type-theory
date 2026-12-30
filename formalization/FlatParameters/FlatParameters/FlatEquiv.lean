import FlatParameters.FiberComparison.Transpose

/-! Inverse equivalences and lifting equivalences through flat. -/
namespace RSTT.FlatParameters
open TT LICS.Mode
variable {Γ : Env} {a b f g p l r z x : Expr} {i j : Nat}

namespace Equiv

def inverseLeftTerm (a f p : Expr) :=
  Expr.bind .lam a (leftPath (a.wk 0) (f.wk 0) (p.wk 0) (.var 0))

def inverseRightTerm (b p : Expr) :=
  Expr.bind .lam b (counitPath (p.wk 0) (.var 0))

theorem inverseLeftTyped (ha : Judges Γ a (.univ i)) (hb : Judges Γ b (.univ j))
    (hf : Judges Γ f (a.fn b)) (hp : Judges Γ p (invertible a b f)) :
    Judges Γ (inverseLeftTerm a f p) (homotopyId a (backwards b p) f) := by
  rw [homotopyId, wk_backwards]
  exact .lam ha (inverseLeft (ha.wk a) (hb.wk a) (hf.wkFn a) (wkInvertible hp a) .here)

theorem inverseRightTyped (hb : Judges Γ b (.univ j))
    (hf : Judges Γ f (a.fn b)) (hp : Judges Γ p (invertible a b f)) :
    Judges Γ (inverseRightTerm b p) (homotopyId b f (backwards b p)) := by
  rw [homotopyId, wk_backwards]
  exact .lam hb (inverseRight (hb.wk b) (hf.wkFn b) (wkInvertible hp b) .here)

def symm (i j : Nat) (a b e : Expr) :=
  let f := Expr.one .fst e
  let p := Expr.one .snd e
  let g := backwards b p
  Expr.pack (equivType b a) g (QuasiInverse.isEquiv j i b a g f
    (inverseRightTerm b p) (inverseLeftTerm a f p))

theorem symmTyped (ha : Judges Γ a (.univ i)) (hb : Judges Γ b (.univ j))
    (he : Judges Γ p (equivType a b)) :
    Judges Γ (symm i j a b p) (equivType b a) := by
  have k := equivProof he
  have g := inverseMap hb k
  exact packEquiv hb ha g (QuasiInverse.isEquivTyped hb ha g (.fst he)
    (inverseRightTyped hb (.fst he) k) (inverseLeftTyped ha hb (.fst he) k))

end Equiv

namespace FlatEquiv

def liftAt (g f l z : Expr) :=
  let t := twice (g.wk 0) (f.wk 0) (.var 0)
  Expr.bind .letFlat z (inverseTerm (.two .flatId t (.var 0))
    (.one .introFlat (.two .app (l.wk 0) (.var 0))))

def lift (a g f l : Expr) :=
  Expr.bind .lam (.one .flat a) (liftAt (g.wk 0) (f.wk 0) (l.wk 0) (.var 0))

def map (i j : Nat) (a b e : Expr) :=
  let f := Expr.one .fst e
  let p := Expr.one .snd e
  let g := backwards b p
  let u := Expr.one .flat a
  let v := Expr.one .flat b
  let t := Expr.one .mapFlat f
  let q := Expr.one .mapFlat g
  let m := lift a g f (Equiv.inverseLeftTerm a f p)
  let n := lift b f g (Equiv.inverseRightTerm b p)
  Expr.pack (equivType u v) t (QuasiInverse.isEquiv i j u v t q m n)

theorem boxed (ha : Judges (Γ.lock flat) a (.univ i))
    (hg : Judges (Γ.lock flat) g (b.fn a)) (hf : Judges (Γ.lock flat) f (a.fn b))
    (hl : Judges (Γ.lock flat) l (homotopyId a g f)) (hx : Judges (Γ.lock flat) x a) :
    Judges Γ (inverseTerm (.two .flatId (twice g f x) x) (.one .introFlat (.two .app l x)))
      (roundTrip (.one .mapFlat g) (.one .mapFlat f) (.one .introFlat x)) := by
  have h := boxPath ha (hg.applyFn (hf.applyFn hx)) hx (applyHomotopy hl hx)
  exact h.conv (roundTripTyped (.flat ha) (.mapFlat hg) (.mapFlat hf) (.introFlat hx))
    (.two (twiceFlatBeta g f x).symm (.refl _))

theorem under (hl : Judges (Γ.lock flat) l (homotopyId a g f)) (t : Expr) (μ : Mode := plain) :
    Judges ((Γ.snoc μ t).lock flat) (l.wk 0) (homotopyId (a.wk 0) (g.wk 0) (f.wk 0)) := by
  rw [← wk_homotopyId]
  exact hl.wkLock t μ

theorem liftAtTyped (ha : Judges (Γ.lock flat) a (.univ i))
    (hg : Judges (Γ.lock flat) g (b.fn a)) (hf : Judges (Γ.lock flat) f (a.fn b))
    (hl : Judges (Γ.lock flat) l (homotopyId a g f)) (hz : Judges Γ z (.one .flat a)) :
    Judges Γ (liftAt g f l z) (roundTrip (.one .mapFlat g) (.one .mapFlat f) z) :=
  flatRoundTrip ha (.mapFlat hg) (.mapFlat hf) hz
    (boxed (ha.wkLock a flat) (hg.lockFn a flat) (hf.lockFn a flat)
      (under hl a flat) (Judges.top (bottom _)))

theorem liftTyped (ha : Judges (Γ.lock flat) a (.univ i))
    (hg : Judges (Γ.lock flat) g (b.fn a)) (hf : Judges (Γ.lock flat) f (a.fn b))
    (hl : Judges (Γ.lock flat) l (homotopyId a g f)) :
    Judges Γ (lift a g f l) (homotopyId (.one .flat a) (.one .mapFlat g) (.one .mapFlat f)) := by
  let t := Expr.one .flat a
  exact .lam (.flat ha) (liftAtTyped (ha.wkLock t) (hg.lockFn t) (hf.lockFn t)
    (under hl t) (Judges.here (a:=t)))

theorem mapTyped (ha : Judges (Γ.lock flat) a (.univ i)) (hb : Judges (Γ.lock flat) b (.univ j))
    (he : Judges (Γ.lock flat) p (equivType a b)) :
    Judges Γ (map i j a b p) (equivType (.one .flat a) (.one .flat b)) := by
  have k := equivProof he
  have f := Judges.fst he
  have g := inverseMap hb k
  have h := liftTyped ha g f (Equiv.inverseLeftTyped ha hb f k)
  have t := liftTyped hb f g (Equiv.inverseRightTyped hb f k)
  exact packEquiv (.flat ha) (.flat hb) (.mapFlat f)
    (QuasiInverse.isEquivTyped (.flat ha) (.flat hb) (.mapFlat f) (.mapFlat g) h t)

end FlatEquiv
end RSTT.FlatParameters
