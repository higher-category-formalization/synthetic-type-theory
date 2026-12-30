import FlatParameters.SectionFiber
import FlatParameters.FiberComparison.Between

/-! Simultaneous substitution into the section comparison. -/
namespace RSTT.FlatParameters.Transpose
open TT
variable {Γ : Env} {x a b f g : Expr} {i j k : Nat}

def lifts (x a f g : Expr) := Expr.bind .pi x
  (fiber (a.wk 0) (f.wk 0) (.two .app (g.wk 0) (.var 0)))

def liftEquiv (x a f g : Expr) :=
  equivType (lifts x a f g) (fiber (x.fn a) (post x a f) g)
def withBase (x a b f : Expr) := Expr.bind .pi (x.fn b)
  (liftEquiv (x.wk 0) (a.wk 0) (f.wk 0) (.var 0))
def withArrow (x a b : Expr) := Expr.bind .pi (a.fn b)
  (withBase (x.wk 0) (a.wk 0) (b.wk 0) (.var 0))
def withTarget (i : Nat) (x a : Expr) := Expr.bind .pi (.univ i)
  (withArrow (x.wk 0) (a.wk 0) (.var 0))
def withSource (i : Nat) (x : Expr) := Expr.bind .pi (.univ i)
  (withTarget i (x.wk 0) (.var 0))

theorem sub_lifts (s : Sub) (x a f g : Expr) :
    sub s (lifts x a f g) = lifts (sub s x) (sub s a) (sub s f) (sub s g) := by
  simp only [lifts,sub,sub_fiber,sub_wk]; rfl

theorem sub_liftEquiv (s : Sub) (x a f g : Expr) :
    sub s (liftEquiv x a f g) = liftEquiv (sub s x) (sub s a) (sub s f) (sub s g) := by
  simp only [liftEquiv, sub_equivType,sub_lifts,sub_fiber,sub_fn,sub_post]

theorem sub_withBase (s : Sub) (x a b f : Expr) :
    sub s (withBase x a b f) = withBase (sub s x) (sub s a) (sub s b) (sub s f) := by
  simp only [withBase,sub,sub_fn,sub_liftEquiv,sub_wk]; rfl

theorem sub_withArrow (s : Sub) (x a b : Expr) :
    sub s (withArrow x a b) = withArrow (sub s x) (sub s a) (sub s b) := by
  simp only [withArrow,sub,sub_fn,sub_withBase,sub_wk]; rfl

theorem sub_withTarget (s : Sub) (i : Nat) (x a : Expr) :
    sub s (withTarget i x a) = withTarget i (sub s x) (sub s a) := by
  simp only [withTarget,sub,sub_withArrow,sub_wk]; rfl

theorem sub_withSource (s : Sub) (i : Nat) (x : Expr) :
    sub s (withSource i x) = withSource i (sub s x) := by
  simp only [withSource,sub,sub_withTarget,sub_wk]; rfl

theorem liftsTyped (hx : Judges Γ x (.univ k)) (ha : Judges Γ a (.univ i))
    (hb : Judges Γ b (.univ j)) (hf : Judges Γ f (a.fn b)) (hg : Judges Γ g (x.fn b)) :
    Judges Γ (lifts x a f g) (.univ (max k (max i j))) :=
  .pi hx (fiberTyped (ha.wk _) (hb.wk _) (hf.wkFn _) ((hg.wkFn _).applyFn .here))

def atParameters (i : Nat) (x a b f g : Expr) :=
  evaluate (evaluate (.two .app (Derivation.sectionProof i) x) a b) f g

theorem atParametersTyped (hx : Judges Γ x (.univ i)) (ha : Judges Γ a (.univ i))
    (hb : Judges Γ b (.univ i)) (hf : Judges Γ f (a.fn b)) (hg : Judges Γ g (x.fn b)) :
    Judges Γ (atParameters i x a b f g) (liftEquiv x a f g) := by
  have t : Judges Γ (Derivation.sectionProof i)
      (.bind .pi (.univ i) (withSource i (.var 0))) := Derivation.sectionTyped Γ i
  have v := t.app hx
  rw [← sub_replace,sub_withSource] at v
  change Judges Γ _ (withSource i x) at v
  have u := v.app ha
  rw [← sub_replace,sub_withTarget,sub_replace,Expr.sub_wk] at u
  change Judges Γ _ (withTarget i x a) at u
  have w := u.app hb
  rw [← sub_replace,sub_withArrow,sub_replace,Expr.sub_wk,sub_replace,Expr.sub_wk] at w
  change Judges Γ _ (withArrow x a b) at w
  have c := w.app hf
  rw [← sub_replace,sub_withBase] at c
  simp only [sub_replace, Expr.sub_wk] at c
  change Judges Γ _ (withBase x a b f) at c
  have d := c.app hg
  rw [← sub_replace,sub_liftEquiv] at d
  simp only [sub_replace,Expr.sub_wk] at d
  exact d

end RSTT.FlatParameters.Transpose
