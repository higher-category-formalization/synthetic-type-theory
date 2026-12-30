import FlatParameters.QuasiInverse.Reach

/-! A term of isEquiv from a quasi-inverse, valid with parameters
in any context and independently chosen universe levels. -/
namespace RSTT.FlatParameters
open TT LICS.Mode
variable {Γ : Env} {a b f g l r y z : Expr} {i j : Nat}
namespace QuasiInverse

def reachPoint (i j : Nat) (a b f g l r y z : Expr) :=
  let w := fiber a f y
  let h := reach i j a b f g l r (.one .fst z) y (.one .snd z)
  let k := repackPath a (FlatFiber.fiberBody f y) z
  concat (max i j) w (center i j a b f g l r y) (repack w z) z h k

def contract (i j : Nat) (a b f g l r y : Expr) :=
  let w := fiber a f y
  Expr.pack (contraction w) (center i j a b f g l r y) (.bind .lam w
    (reachPoint i j (a.wk 0) (b.wk 0) (f.wk 0) (g.wk 0) (l.wk 0) (r.wk 0) (y.wk 0) (.var 0)))

def isEquiv (i j : Nat) (a b f g l r : Expr) :=
  Expr.bind .lam b (contract i j (a.wk 0) (b.wk 0) (f.wk 0) (g.wk 0)
    (l.wk 0) (r.wk 0) (.var 0))

theorem wk_center (i j : Nat) (a b f g l r y : Expr) :
    (center i j a b f g l r y).wk 0 =
      center i j (a.wk 0) (b.wk 0) (f.wk 0) (g.wk 0) (l.wk 0) (r.wk 0) (y.wk 0) := by
  simp only [wk_subst, sub_center]

section
variable (ha : Judges Γ a (.univ i)) (hb : Judges Γ b (.univ j))
    (hf : Judges Γ f (a.fn b)) (hg : Judges Γ g (b.fn a))
    (hl : Judges Γ l (homotopyId a g f)) (hr : Judges Γ r (homotopyId b f g))
include ha hb hf hg hl hr

theorem reachPointTyped (hy : Judges Γ y b) (hz : Judges Γ z (fiber a f y)) :
    Judges Γ (reachPoint i j a b f g l r y z) (.two .ident (center i j a b f g l r y) z) := by
  have w := fiberTyped ha hb hf hy
  have h := reachTyped ha hb hf hg hl hr (.fst hz) hy (pathOfFiber hz)
  have k := repackPathTyped ha (FlatFiber.fiberBodyTyped ha hb hf hy) hz
  exact w.concat (centerTyped ha hb hf hg hl hr hy) (repackTyped w hz) hz h k

theorem contractTyped (hy : Judges Γ y b) :
    Judges Γ (contract i j a b f g l r y) (contraction (fiber a f y)) := by
  let w := fiber a f y
  have hw := fiberTyped ha hb hf hy
  have c := centerTyped ha hb hf hg hl hr hy
  have z := Judges.here (Γ:=Γ) (a:=fiber a f y)
  rw [wk_fiber] at z
  have h := reachPointTyped (ha.wk w) (hb.wk w) (hf.wkFn w) (hg.wkFn w)
    (wkHomotopy hl w) (wkHomotopy hr w) (hy.wk w) z
  rw [← wk_center] at h
  refine Judges.pack (contractionTyped hw) c ?_
  rw [Expr.subst, Expr.sub_wk]
  exact .lam hw h

theorem isEquivTyped :
    Judges Γ (isEquiv i j a b f g l r) (invertible a b f) :=
  .lam hb (contractTyped (ha.wk b) (hb.wk b) (hf.wkFn b) (hg.wkFn b)
    (wkHomotopy hl b) (wkHomotopy hr b) .here)

end
end QuasiInverse

namespace FlatFiber

def comparison (i j : Nat) (a b f y : Expr) :=
  QuasiInverse.isEquiv (max i j) (max i j) (left a f y) (right a f y) (forward a f y)
    (back j a b f y) (leftLawTerm i j a b f y) (rightLawTerm i j a b f y)

theorem comparisonTyped (ha : Judges (Γ.lock flat) a (.univ i))
    (hb : Judges (Γ.lock flat) b (.univ j)) (hf : Judges (Γ.lock flat) f (a.fn b))
    (hy : Judges (Γ.lock flat) y b) :
    Judges Γ (comparison i j a b f y) (invertible (left a f y) (right a f y) (forward a f y)) :=
  QuasiInverse.isEquivTyped (leftTyped ha hb hf hy) (rightTyped ha hb hf hy)
    (forwardTyped ha hb hf hy) (backTyped ha hb hf hy)
    (leftLawTyped ha hb hf hy) (rightLawTyped ha hb hf hy)

end FlatFiber
end RSTT.FlatParameters
