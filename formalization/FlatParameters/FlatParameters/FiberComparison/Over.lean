import FlatParameters.FiberComparison.Embedding

/-! Pointwise equivalences of the path families in two fibers over
the same domain induce an equivalence of their total spaces. -/
namespace RSTT.FlatParameters.Over
open TT FlatFiber
variable {Γ : Env} {a b c f h y d x z e : Expr} {i j l : Nat}

def family (a f h y d : Expr) :=
  Expr.bind .pi a (equivType (fiberBody f y) (fiberBody h d))

theorem sub_family (s : Sub) (a f h y d : Expr) :
    sub s (family a f h y d) =
      family (sub s a) (sub s f) (sub s h) (sub s y) (sub s d) := by
  simp only [family, sub, sub_equivType, fiberBody, sub_wk]; rfl

theorem wkFamily (he : Judges Γ e (family a f h y d)) (t : Expr) :
    Judges (Γ.bind t) (e.wk 0) (family (a.wk 0) (f.wk 0) (h.wk 0) (y.wk 0) (d.wk 0)) := by
  have v := he.wk t
  rw [wk_subst (family _ _ _ _ _), sub_family] at v
  simp only [wk_subst] at *
  exact v

theorem atPoint (he : Judges Γ e (family a f h y d)) (hx : Judges Γ x a) :
    Judges Γ (.two .app e x) (equivType
      (.two .ident (.two .app f x) y) (.two .ident (.two .app h x) d)) := by
  have v := he.app hx
  rw [← sub_replace, sub_equivType, sub_replace, sub_replace] at v
  simp only [fiberBody, Expr.subst, Expr.sub_wk] at v
  exact v

def send (e x p : Expr) := Expr.two .app (.one .fst (.two .app e x)) p
def take (e x p : Expr) := inverseTerm (.one .snd (.two .app e x)) p

def go (a h d e z : Expr) := Expr.pack (fiber a h d) (.one .fst z)
  (send e (.one .fst z) (.one .snd z))

def come (a f y e z : Expr) := Expr.pack (fiber a f y) (.one .fst z)
  (take e (.one .fst z) (.one .snd z))

def front (a f h y d e : Expr) := Expr.bind .lam (fiber a f y)
  (go (a.wk 0) (h.wk 0) (d.wk 0) (e.wk 0) (.var 0))

def rear (a f h y d e : Expr) := Expr.bind .lam (fiber a h d)
  (come (a.wk 0) (f.wk 0) (y.wk 0) (e.wk 0) (.var 0))

theorem sub_go (s : Sub) (a h d e z : Expr) :
    sub s (go a h d e z) = go (sub s a) (sub s h) (sub s d) (sub s e) (sub s z) := by
  simp only [go, send, sub, sub_fiber]

theorem sub_come (s : Sub) (a f y e z : Expr) :
    sub s (come a f y e z) = come (sub s a) (sub s f) (sub s y) (sub s e) (sub s z) := by
  simp only [come, take, inverseTerm, chosen, sub, sub_fiber]

theorem wk_front (a f h y d e : Expr) :
    (front a f h y d e).wk 0 =
      front (a.wk 0) (f.wk 0) (h.wk 0) (y.wk 0) (d.wk 0) (e.wk 0) := by
  simp only [wk_subst]
  simp only [front, sub, sub_go, sub_fiber, sub_wk]; rfl

theorem wk_rear (a f h y d e : Expr) :
    (rear a f h y d e).wk 0 =
      rear (a.wk 0) (f.wk 0) (h.wk 0) (y.wk 0) (d.wk 0) (e.wk 0) := by
  simp only [wk_subst]
  simp only [rear, sub, sub_come, sub_fiber, sub_wk]; rfl

theorem frontBeta (a f h y d e z : Expr) :
    Conv (.two .app (front a f h y d e) z) (go a h d e z) := by
  apply Conv.trans .beta
  rw [← sub_replace, sub_go]
  simp only [sub_replace, Expr.sub_wk]; exact .refl _

theorem rearBeta (a f h y d e z : Expr) :
    Conv (.two .app (rear a f h y d e) z) (come a f y e z) := by
  apply Conv.trans .beta
  rw [← sub_replace, sub_come]
  simp only [sub_replace, Expr.sub_wk]; exact .refl _

theorem frontPack (a f h y d e x p : Expr) :
    Conv (.two .app (front a f h y d e) (.pack (fiber a f y) x p))
      (.pack (fiber a h d) x (send e x p)) :=
  .trans (frontBeta _ _ _ _ _ _ _) (.pack (.refl _) .fst (.two (.one (.two (.refl _) .fst)) .snd))

theorem rearPack (a f h y d e x p : Expr) :
    Conv (.two .app (rear a f h y d e) (.pack (fiber a h d) x p))
      (.pack (fiber a f y) x (take e x p)) :=
  .trans (rearBeta _ _ _ _ _ _ _)
    (.pack (.refl _) .fst (.one (.one (.two (.one (.two (.refl _) .fst)) .snd))))

section
variable (ha : Judges Γ a (.univ i)) (hb : Judges Γ b (.univ j)) (hc : Judges Γ c (.univ l))
    (hf : Judges Γ f (a.fn b)) (hh : Judges Γ h (a.fn c))
    (hy : Judges Γ y b) (hd : Judges Γ d c) (he : Judges Γ e (family a f h y d))
include ha hb hc hf hh hy hd he

omit hb hf hy in
theorem goTyped (hz : Judges Γ z (fiber a f y)) : Judges Γ (go a h d e z) (fiber a h d) :=
  pairFiber ha hc hh hd (.fst hz)
    ((Judges.fst (atPoint he (.fst hz))).applyFn (pathOfFiber hz))

omit hc hh hd in
theorem comeTyped (hz : Judges Γ z (fiber a h d)) : Judges Γ (come a f y e z) (fiber a f y) :=
  pairFiber ha hb hf hy (.fst hz)
    (inverseAt (equivProof (atPoint he (.fst hz))) (pathOfFiber hz))

theorem frontTyped : Judges Γ (front a f h y d e) ((fiber a f y).fn (fiber a h d)) := by
  let w := fiber a f y
  have z := Judges.here (Γ:=Γ) (a:=fiber a f y)
  rw [wk_fiber] at z
  rw [Expr.fn, wk_fiber]
  exact .lam (fiberTyped ha hb hf hy)
    (goTyped (ha.wk w) (hc.wk w) (hh.wkFn w) (hd.wk w) (wkFamily he w) z)

theorem rearTyped : Judges Γ (rear a f h y d e) ((fiber a h d).fn (fiber a f y)) := by
  let w := fiber a h d
  have z := Judges.here (Γ:=Γ) (a:=fiber a h d)
  rw [wk_fiber] at z
  rw [Expr.fn, wk_fiber]
  exact .lam (fiberTyped ha hc hh hd)
    (comeTyped (ha.wk w) (hb.wk w) (hf.wkFn w) (hy.wk w) (wkFamily he w) z)

end
end RSTT.FlatParameters.Over
