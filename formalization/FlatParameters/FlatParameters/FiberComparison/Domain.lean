import FlatParameters.FiberComparison.OverPaths

/-! Change of domain in a fiber. Transport a path along a varying
preimage and project the resulting pair back over the new domain. -/
namespace RSTT.FlatParameters.Domain
open TT
variable {Γ : Env} {a c d v h x y z p q t w : Expr} {i k l : Nat}

def point (h d x : Expr) := Expr.two .ident (.two .app h x) d
def preType (a v h d : Expr) := fiber a (after a h v) d

def go (c v h d z : Expr) :=
  Expr.pack (fiber c h d) (.two .app v (.one .fst z)) (.one .snd z)

def front (a c v h d : Expr) :=
  Expr.bind .lam (preType a v h d) (go (c.wk 0) (v.wk 0) (h.wk 0) (d.wk 0) (.var 0))

def motive (h d u : Expr) :=
  (point (shift2 h) (shift2 d) (.var 1)).fn (point (shift2 h) (shift2 d) (shift2 u))

def shift (l : Nat) (c h d u x q : Expr) :=
  pathRec l c u (motive h d u) (.bind .lam (point h d u) (.var 0)) x q

def undo (l : Nat) (a c v h d x y q p : Expr) :=
  Expr.pack (preType a v h d) y (.two .app (shift l c h d (.two .app v y) x q) p)

def reduce (l : Nat) (a c v h d x p : Expr) :=
  Expr.bind .lam (fiber a v x)
    (undo l (a.wk 0) (c.wk 0) (v.wk 0) (h.wk 0) (d.wk 0) (x.wk 0)
      (.one .fst (.var 0)) (.one .snd (.var 0)) (p.wk 0))

def fromAt (l : Nat) (a c v h d t z : Expr) :=
  Expr.two .app (reduce l a c v h d (.one .fst z) (.one .snd z)) (chosen t (.one .fst z))

def rear (l : Nat) (a c v h d t : Expr) :=
  Expr.bind .lam (fiber c h d)
    (fromAt l (a.wk 0) (c.wk 0) (v.wk 0) (h.wk 0) (d.wk 0) (t.wk 0) (.var 0))

theorem sub_preType (s : Sub) (a v h d : Expr) :
    sub s (preType a v h d) = preType (sub s a) (sub s v) (sub s h) (sub s d) := by
  rw [preType, sub_fiber, sub_after]; rfl

theorem wk_preType (a v h d : Expr) :
    (preType a v h d).wk 0 = preType (a.wk 0) (v.wk 0) (h.wk 0) (d.wk 0) := by
  simp only [wk_subst, sub_preType]

theorem feedMotive (h d u x q : Expr) : sub (feed x q) (motive h d u) = (point h d x).fn (point h d u) := by
  simp only [motive, point, sub_fn, sub, feed1, feed2]

theorem sub_shift (s : Sub) (l : Nat) (c h d u x q : Expr) :
    sub s (shift l c h d u x q) =
      shift l (sub s c) (sub s h) (sub s d) (sub s u) (sub s x) (sub s q) := by
  simp only [shift, pathRec, evaluate, pathMotive, identAt, motive, point, shift2, sub, sub_wk, sub_fn]; rfl

theorem shiftRefl (l : Nat) (c h d u p : Expr) :
    Conv (.two .app (shift l c h d u u (.one .refl u)) p) p :=
  .trans (.two .ind (.refl _)) .beta

theorem sub_undo (s : Sub) (l : Nat) (a c v h d x y q p : Expr) :
    sub s (undo l a c v h d x y q p) = undo l (sub s a) (sub s c) (sub s v)
      (sub s h) (sub s d) (sub s x) (sub s y) (sub s q) (sub s p) := by
  simp only [undo, sub_preType, sub_shift, sub]

theorem sub_reduce (s : Sub) (l : Nat) (a c v h d x p : Expr) :
    sub s (reduce l a c v h d x p) =
      reduce l (sub s a) (sub s c) (sub s v) (sub s h) (sub s d) (sub s x) (sub s p) := by
  simp only [reduce, sub_undo, sub, sub_fiber, sub_wk]; rfl

theorem sub_fromAt (s : Sub) (l : Nat) (a c v h d t z : Expr) :
    sub s (fromAt l a c v h d t z) =
      fromAt l (sub s a) (sub s c) (sub s v) (sub s h) (sub s d) (sub s t) (sub s z) := by
  simp only [fromAt, chosen, sub_reduce, sub]

theorem sub_front (s : Sub) (a c v h d : Expr) :
    sub s (front a c v h d) = front (sub s a) (sub s c) (sub s v) (sub s h) (sub s d) := by
  simp only [front, go, sub_preType, sub_fiber, sub, sub_wk]; rfl

theorem sub_rear (s : Sub) (l : Nat) (a c v h d t : Expr) :
    sub s (rear l a c v h d t) = rear l (sub s a) (sub s c) (sub s v) (sub s h) (sub s d) (sub s t) := by
  simp only [rear, sub_fiber, sub, sub_fromAt, sub_wk]; rfl

theorem goBeta (a c v h d z : Expr) :
    Conv (.two .app (front a c v h d) z) (go c v h d z) := by
  apply Conv.trans .beta
  rw [← sub_replace]
  simp only [go, sub, sub_fiber]
  simp only [sub_replace, Expr.sub_wk]; exact .refl _

theorem rearBeta (l : Nat) (a c v h d t z : Expr) :
    Conv (.two .app (rear l a c v h d t) z) (fromAt l a c v h d t z) := by
  apply Conv.trans .beta
  rw [← sub_replace, sub_fromAt]
  simp only [sub_replace, Expr.sub_wk]; exact .refl _

theorem reduceBeta (l : Nat) (a c v h d x p w : Expr) :
    Conv (.two .app (reduce l a c v h d x p) w)
      (undo l a c v h d x (.one .fst w) (.one .snd w) p) := by
  apply Conv.trans .beta
  rw [← sub_replace, sub_undo]
  simp only [sub_replace, Expr.subst, Expr.sub_wk]; exact .refl _

theorem shiftTyped {b u : Expr} (hc : Judges Γ c (.univ k))
    (hb : Judges Γ b (.univ l)) (hh : Judges Γ h (c.fn b))
    (hd : Judges Γ d b) (hu : Judges Γ u c) (hx : Judges Γ x c)
    (hq : Judges Γ q (.two .ident u x)) :
    Judges Γ (shift l c h d u x q) ((point h d x).fn (point h d u)) := by
  have t := Judges.ident hb (hh.applyFn hu) hd
  have m := (Judges.ident (alongLift hb c u) ((alongFn hh c u).applyFn (alongPoint Γ c u))
    (alongLift hd c u)).fn (alongLift t c u)
  rw [Nat.max_self] at m
  rw [← feedMotive h d u x q]
  refine pathRecTyped hc hu m ?_ hx hq
  rw [feedMotive]
  exact .lam t .here

end RSTT.FlatParameters.Domain
