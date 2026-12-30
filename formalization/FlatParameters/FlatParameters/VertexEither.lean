import FlatParameters.VertexFace

/-! Transport of a truncated disjunction along ordinary functions
in the ambient context. -/
namespace RSTT.FlatParameters.Probes.Points
open TT Derivation.GluingHorn

def output (a b c d : Expr) := (a.fn c).fn ((b.fn d).fn ((disjoin a b).fn (disjoin c d)))
def lastArg (a b c : Expr) := Expr.bind .pi (.univ 0)
  (output (a.wk 0) (b.wk 0) (c.wk 0) (.var 0))
def third (a b : Expr) := Expr.bind .pi (.univ 0) (lastArg (a.wk 0) (b.wk 0) (.var 0))
def second (a : Expr) := Expr.bind .pi (.univ 0) (third (a.wk 0) (.var 0))

theorem sub_output (s : Sub) (a b c d : Expr) :
    sub s (output a b c d) = output (sub s a) (sub s b) (sub s c) (sub s d) := by
  simp only [output,sub_fn,disjoin,sub]
theorem sub_lastArg (s : Sub) (a b c : Expr) :
    sub s (lastArg a b c) = lastArg (sub s a) (sub s b) (sub s c) := by
  simp only [lastArg,sub,sub_output,sub_wk]; rfl
theorem sub_third (s : Sub) (a b : Expr) :
    sub s (third a b) = third (sub s a) (sub s b) := by
  simp only [third,sub,sub_lastArg,sub_wk]; rfl
theorem sub_second (s : Sub) (a : Expr) : sub s (second a) = second (sub s a) := by
  simp only [second,sub,sub_third,sub_wk]; rfl

theorem move {Γ : Env} {a b c d f g t : Expr}
    (ha : Judges Γ a (.univ 0)) (hb : Judges Γ b (.univ 0))
    (hc : Judges Γ c (.univ 0)) (hd : Judges Γ d (.univ 0))
    (hf : Judges Γ f (a.fn c)) (hg : Judges Γ g (b.fn d))
    (ht : Judges Γ t (disjoin a b)) :
    ∃ z, Judges Γ z (disjoin c d) := by
  have x : Judges Γ moveOp (.bind .pi (.univ 0) (second (.var 0))) := moveTyped _
  have y := x.app ha
  rw [← sub_replace,sub_second] at y
  change Judges Γ _ (second a) at y
  have z := y.app hb
  rw [← sub_replace,sub_third,sub_replace,Expr.sub_wk] at z
  change Judges Γ _ (third a b) at z
  have w := z.app hc
  rw [← sub_replace,sub_lastArg,sub_replace,Expr.sub_wk,sub_replace,Expr.sub_wk] at w
  change Judges Γ _ (lastArg a b c) at w
  have u := w.app hd
  rw [← sub_replace,sub_output] at u
  simp only [sub_replace,Expr.sub_wk] at u
  exact ⟨_, ((u.applyFn hf).applyFn hg).applyFn ht⟩

end RSTT.FlatParameters.Probes.Points
