import FlatParameters.PropItself

/-! Use two implications to compare proposition-valued terms.
No premise concerning the type of codes is needed for this step. -/
namespace RSTT.FlatParameters.SubtypeTest
open TT Derivation Categories
set_option maxRecDepth 22000
set_option maxHeartbeats 2100000

variable {Γ : Env} {a b f g u v : Expr}

def implication (a b : Expr) := (a.fn b).fn ((b.fn a).fn
  ((Test.prop a).fn ((Test.prop b).fn (equivType a b))))
def withTarget (a : Expr) := Expr.bind .pi (.univ 1) (implication (a.wk 0) (.var 0))
def via (a b f g u v : Expr) := evaluate (evaluate (evaluate (both 1) a b) f g) u v

theorem sub_implication (s : Sub) (a b : Expr) :
    sub s (implication a b) = implication (sub s a) (sub s b) := by
  simp only [implication,sub_fn,Test.sub_prop,sub_equivType]

theorem sub_withTarget (s : Sub) (a : Expr) :
    sub s (withTarget a) = withTarget (sub s a) := by
  simp only [withTarget,sub,sub_implication,sub_wk]; rfl

theorem viaTyped (ha : Judges Γ a (.univ 1)) (hb : Judges Γ b (.univ 1))
    (hf : Judges Γ f (a.fn b)) (hg : Judges Γ g (b.fn a))
    (hu : Judges Γ u (Test.prop a)) (hv : Judges Γ v (Test.prop b)) :
    Judges Γ (via a b f g u v) (equivType a b) := by
  have k : Judges Γ (both 1) (.bind .pi (.univ 1) (withTarget (.var 0))) := bothTyped Γ 1
  have s := k.app ha
  rw [← sub_replace,sub_withTarget] at s
  change Judges Γ _ (withTarget a) at s
  have t := s.app hb
  rw [← sub_replace,sub_implication,sub_replace,Expr.sub_wk] at t
  exact (((t.applyFn hf).applyFn hg).applyFn hu).applyFn hv

def uniqueProof (a : Expr) := Expr.two .app (shift 1 Selection.selfProof.read) a

theorem uniqueProofTyped (ha : Judges Γ a (.univ 1)) :
    Judges Γ (uniqueProof a) (Test.prop (Test.prop a)) := by
  have k : Judges Γ (shift 1 Selection.selfProof.read)
      (.bind .pi (.univ 1) (Test.prop (Test.prop (.var 0)))) := Selection.selfTyped.closed 1 Γ
  have t := k.app ha
  rw [← sub_replace,Test.sub_prop,Test.sub_prop] at t
  exact t

end RSTT.FlatParameters.SubtypeTest
