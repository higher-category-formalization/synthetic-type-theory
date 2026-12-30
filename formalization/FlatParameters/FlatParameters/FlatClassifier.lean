import FlatParameters.Classification

/-! From the fiberwise classification of names of flat families
to a comparison with the flat dependent sum of all families. -/
namespace RSTT.FlatParameters.Descent
open TT LICS.Mode
variable {Γ : Env} {a c p f e y : Expr} {i : Nat}

def resolve (i : Nat) (a c f p y e : Expr) :=
  let b := Display.total c p
  let g := Display.fst c p
  let u := FlatFiber.right a f y
  let v := FlatFiber.left a f y
  let w := Expr.one .flat (.two .app p y)
  let r := FlatFiber.left b g y
  let t := FlatFiber.right b g y
  Equiv.compose i i u w t (Equiv.compose i i u v w (FlatFiber.asInverse i i a c f y) e)
    (Equiv.compose i i w r t
      (FlatEquiv.map i i (.two .app p y) (Display.over c p y) (Display.pointComparison i i c p y))
      (FlatFiber.asEquiv i i b c g y))

def classify (i : Nat) (a c f p e : Expr) :=
  glue i a (Display.total c p) c f (Display.fst c p)
    (resolve i (a.wk 0) (c.wk 0) (f.wk 0) (p.wk 0) (.var 0) e)

section
variable (ha : Judges (Γ.lock flat) a (.univ i)) (hc : Judges (Γ.lock flat) c (.univ i))
    (hf : Judges (Γ.lock flat) f (a.fn c)) (hp : Judges (Γ.lock flat) p (c.fn (.univ i)))
include ha hc hf hp

theorem resolveTyped (hy : Judges (Γ.lock flat) y c)
    (he : Judges Γ e (equivType (FlatFiber.left a f y) (.one .flat (.two .app p y)))) :
    Judges Γ (resolve i a c f p y e)
      (equivType (FlatFiber.right a f y) (FlatFiber.right (Display.total c p) (Display.fst c p) y)) := by
  have b := Display.totalTyped hc hp
  rw [Nat.max_self] at b
  have g := Display.fstTyped hc hp
  have u := FlatFiber.rightTyped ha hc hf hy
  have v := FlatFiber.leftTyped ha hc hf hy
  have w := hp.applyFn hy
  have r := Display.overTyped hc hp hy
  have t := FlatFiber.rightTyped b hc g hy
  simp only [Nat.max_self] at u v r t
  have d := FlatEquiv.mapTyped w r (Display.pointComparisonTyped hc hp hy)
  exact Equiv.composeTyped u (.flat w) t
    (Equiv.composeTyped u v (.flat w) (FlatFiber.asInverseTyped ha hc hf hy) he)
    (Equiv.composeTyped (.flat w) (.flat r) t d (FlatFiber.asEquivTyped b hc g hy))

theorem classifyTyped
    (he : Judges (Γ.snoc flat c) e (equivType (FlatFiber.left (a.wk 0) (f.wk 0) (.var 0))
      (.one .flat (Display.eval p)))) :
    Judges Γ (classify i a c f p e)
      (equivType (.one .flat a) (.one .flat (Display.total c p))) := by
  have b := Display.totalTyped hc hp
  rw [Nat.max_self] at b
  refine glueTyped ha b hc hf (Display.fstTyped hc hp) ?_
  rw [Display.wk_total,Display.wk_fst]
  exact resolveTyped (ha.wkLock c flat) (hc.wkLock c flat) (hf.lockFn c flat)
    (hp.lockFn c flat) (Judges.top (bottom _)) he

end
end RSTT.FlatParameters.Descent
