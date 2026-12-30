import FlatParameters.QuasiInverse.LiftPath

/-! At fixed y, send a based path g y = x to a point of fiber f y.
Using J, every such point is connected to the image of reflexivity. -/
namespace RSTT.FlatParameters.QuasiInverse
open TT
variable {Γ : Env} {a b f g l r p q u v x y z : Expr} {i j : Nat}

def display (i j : Nat) (a b f g l r y x q : Expr) :=
  let w := twice g f x
  let h := Expr.two .app g y
  let e := concat i a w x h (.two .app l x) (reverse i a h x q)
  Expr.pack (fiber a f y) x (liftPath j a b f g r (.two .app f x) y e)

def center (i j : Nat) (a b f g l r y : Expr) :=
  let h := Expr.two .app g y
  display i j a b f g l r y h (.one .refl h)

def moveType (i j : Nat) (a b f g l r y x q : Expr) :=
  Expr.two .ident (center i j a b f g l r y) (display i j a b f g l r y x q)

def moveBody (i j : Nat) (a b f g l r y : Expr) :=
  moveType i j (shift2 a) (shift2 b) (shift2 f) (shift2 g) (shift2 l) (shift2 r)
    (shift2 y) (.var 1) (.var 0)

def move (i j : Nat) (a b f g l r y x q : Expr) :=
  pathRec (max i j) a (.two .app g y) (moveBody i j a b f g l r y)
    (.one .refl (center i j a b f g l r y)) x q

theorem sub_display (s : Sub) (i j : Nat) (a b f g l r y x q : Expr) :
    sub s (display i j a b f g l r y x q) =
      display i j (sub s a) (sub s b) (sub s f) (sub s g) (sub s l) (sub s r)
        (sub s y) (sub s x) (sub s q) := by
  simp only [display, twice, sub, sub_fiber, sub_liftPath, concat_sub, reverse_sub]

theorem sub_center (s : Sub) (i j : Nat) (a b f g l r y : Expr) :
    sub s (center i j a b f g l r y) =
      center i j (sub s a) (sub s b) (sub s f) (sub s g) (sub s l) (sub s r) (sub s y) := by
  simp only [center, sub_display, sub]

theorem feedMove (i j : Nat) (a b f g l r y x q : Expr) :
    sub (feed x q) (moveBody i j a b f g l r y) = moveType i j a b f g l r y x q := by
  simp only [moveBody, moveType, sub, sub_center, sub_display, feed0, feed1, feed2]

section
variable (ha : Judges Γ a (.univ i)) (hb : Judges Γ b (.univ j))
    (hf : Judges Γ f (a.fn b)) (hg : Judges Γ g (b.fn a))
    (hl : Judges Γ l (homotopyId a g f)) (hr : Judges Γ r (homotopyId b f g))
include ha hb hf hg hl hr

theorem displayTyped (hy : Judges Γ y b) (hx : Judges Γ x a)
    (hq : Judges Γ q (.two .ident (.two .app g y) x)) :
    Judges Γ (display i j a b f g l r y x q) (fiber a f y) := by
  have w := hg.applyFn (hf.applyFn hx)
  have h := hg.applyFn hy
  have e := ha.concat w hx h (applyHomotopy hl hx) (ha.reverse h hx hq)
  exact pairFiber ha hb hf hy hx (liftPathTyped ha hb hf hg hr (hf.applyFn hx) hy e)

theorem centerTyped (hy : Judges Γ y b) :
    Judges Γ (center i j a b f g l r y) (fiber a f y) :=
  displayTyped ha hb hf hg hl hr hy (hg.applyFn hy) (.refl (hg.applyFn hy))

theorem moveTypeTyped (hy : Judges Γ y b) (hx : Judges Γ x a)
    (hq : Judges Γ q (.two .ident (.two .app g y) x)) :
    Judges Γ (moveType i j a b f g l r y x q) (.univ (max i j)) :=
  .ident (fiberTyped ha hb hf hy) (centerTyped ha hb hf hg hl hr hy)
    (displayTyped ha hb hf hg hl hr hy hx hq)

theorem moveTyped (hy : Judges Γ y b) (hx : Judges Γ x a)
    (hq : Judges Γ q (.two .ident (.two .app g y) x)) :
    Judges Γ (move i j a b f g l r y x q) (moveType i j a b f g l r y x q) := by
  let h := Expr.two .app g y
  have m := moveTypeTyped (alongLift ha a h) (alongLift hb a h)
    (alongFn hf a h) (alongFn hg a h) (alongHomotopy hl a h) (alongHomotopy hr a h)
    (alongLift hy a h) (alongPoint Γ a h) (alongPath Γ a h)
  rw [← feedMove]
  refine pathRecTyped ha (hg.applyFn hy) m ?_ hx hq
  rw [feedMove]
  exact .refl (centerTyped ha hb hf hg hl hr hy)

end
end RSTT.FlatParameters.QuasiInverse
