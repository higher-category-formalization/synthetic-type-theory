import FlatParameters.QuasiInverse.Display

/-! At y = f x use the two cancellation laws to compare the
chosen lifted path with reflexivity. A second application of J then
reaches every pair (x,p) in the fiber. -/
namespace RSTT.FlatParameters.QuasiInverse
open TT
variable {Γ : Env} {a b f g l r p q x y z : Expr} {i j : Nat}

def reachType (i j : Nat) (a b f g l r x y p : Expr) :=
  Expr.two .ident (center i j a b f g l r y) (.pack (fiber a f y) x p)

def atRefl (i j : Nat) (a b f g l r x : Expr) :=
  let u := Expr.two .app f x
  let q := Expr.two .app l x
  let e := move i j a b f g l r u x q
  let h := Expr.two .ap (FlatFiber.pairMap a f u x) (straighten i j a b f g r u x q)
  concat (max i j) (fiber a f u) (center i j a b f g l r u)
    (display i j a b f g l r u x q) (.pack (fiber a f u) x (.one .refl u)) e h

def reachBody (i j : Nat) (a b f g l r x : Expr) :=
  reachType i j (shift2 a) (shift2 b) (shift2 f) (shift2 g) (shift2 l) (shift2 r)
    (shift2 x) (.var 1) (.var 0)

def reach (i j : Nat) (a b f g l r x y p : Expr) :=
  pathRec (max i j) b (.two .app f x) (reachBody i j a b f g l r x)
    (atRefl i j a b f g l r x) y p

theorem feedReach (i j : Nat) (a b f g l r x y p : Expr) :
    sub (feed y p) (reachBody i j a b f g l r x) = reachType i j a b f g l r x y p := by
  simp only [reachBody, reachType, sub, sub_center, sub_fiber, feed0, feed1, feed2]

theorem pairFnTyped (ha : Judges Γ a (.univ i)) (hb : Judges Γ b (.univ j))
    (hf : Judges Γ f (a.fn b)) (hy : Judges Γ y b) (hx : Judges Γ x a) :
    Judges Γ (FlatFiber.pairMap a f y x) ((Expr.two .ident (.two .app f x) y).fn (fiber a f y)) := by
  let d := Expr.two .ident (.two .app f x) y
  have v := Judges.here (Γ:=Γ) (a:=d)
  have h := pairFiber (ha.wk d) (hb.wk d) (hf.wkFn d) (hy.wk d) (hx.wk d) v
  unfold FlatFiber.pairMap
  rw [Expr.fn, wk_fiber]
  exact .lam (.ident hb (hf.applyFn hx) hy) h

section
variable (ha : Judges Γ a (.univ i)) (hb : Judges Γ b (.univ j))
    (hf : Judges Γ f (a.fn b)) (hg : Judges Γ g (b.fn a))
    (hl : Judges Γ l (homotopyId a g f)) (hr : Judges Γ r (homotopyId b f g))
include ha hb hf hg hl hr

theorem atReflTyped (hx : Judges Γ x a) :
    Judges Γ (atRefl i j a b f g l r x)
      (reachType i j a b f g l r x (.two .app f x) (.one .refl (.two .app f x))) := by
  have u := hf.applyFn hx
  have q := applyHomotopy hl hx
  have e := moveTyped ha hb hf hg hl hr u hx q
  have w := hg.applyFn u
  have t := ha.concat w hx w q (ha.reverse w hx q)
  have m := liftPathTyped ha hb hf hg hr u u t
  have h := (pairFnTyped ha hb hf u hx).ap m (.refl u)
    (straightenTyped ha hb hf hg hr u hx q)
  have d := fiberTyped ha hb hf u
  have c := centerTyped ha hb hf hg hl hr u
  have v := displayTyped ha hb hf hg hl hr u hx q
  have z := pairFiber ha hb hf u hx (.refl u)
  have k := h.conv (.ident d v z) (.two
    (FlatFiber.pairMapBeta _ _ _ _ _) (FlatFiber.pairMapBeta _ _ _ _ _))
  exact d.concat c v z e k

theorem reachTypeTyped (hx : Judges Γ x a) (hy : Judges Γ y b)
    (hp : Judges Γ p (.two .ident (.two .app f x) y)) :
    Judges Γ (reachType i j a b f g l r x y p) (.univ (max i j)) :=
  .ident (fiberTyped ha hb hf hy) (centerTyped ha hb hf hg hl hr hy) (pairFiber ha hb hf hy hx hp)

theorem reachTyped (hx : Judges Γ x a) (hy : Judges Γ y b)
    (hp : Judges Γ p (.two .ident (.two .app f x) y)) :
    Judges Γ (reach i j a b f g l r x y p) (reachType i j a b f g l r x y p) := by
  let u := Expr.two .app f x
  have m := reachTypeTyped (alongLift ha b u) (alongLift hb b u)
    (alongFn hf b u) (alongFn hg b u) (alongHomotopy hl b u) (alongHomotopy hr b u)
    (alongLift hx b u) (alongPoint Γ b u) (alongPath Γ b u)
  rw [← feedReach]
  refine pathRecTyped hb (hf.applyFn hx) m ?_ hy hp
  rw [feedReach]
  exact atReflTyped ha hb hf hg hl hr hx

end
end RSTT.FlatParameters.QuasiInverse
