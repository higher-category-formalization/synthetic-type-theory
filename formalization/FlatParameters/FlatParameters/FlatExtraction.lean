import FlatParameters.TakeComponent

/-! Recover uniqueness of a factor from uniqueness of a product
together with a point in the complementary factor. -/
namespace RSTT.FlatParameters.SubtypeTest
open TT Derivation Categories
set_option maxRecDepth 22000
set_option maxHeartbeats 2100000

open LICS.Mode Products
variable {Γ : Env} {a b x u e : Expr}

def extractArg (a b : Expr) := a.fn ((Test.prop (pairOf a b)).fn (Test.prop b))
def extractAt (a : Expr) := Expr.bind .pi (.univ 1) (extractArg (a.wk 0) (.var 0))
def extract (a b x u : Expr) := evaluate (evaluate (shift 1 (Selection.omitted 0).read) a b) x u

theorem sub_extractArg (s : Sub) (a b : Expr) :
    sub s (extractArg a b) = extractArg (sub s a) (sub s b) := by
  simp only [extractArg,sub_fn,Test.sub_prop,sub_pairOf]

theorem sub_extractAt (s : Sub) (a : Expr) :
    sub s (extractAt a) = extractAt (sub s a) := by
  simp only [extractAt,sub,sub_extractArg,sub_wk]; rfl

theorem extractTyped (ha : Judges Γ a (.univ 1)) (hb : Judges Γ b (.univ 1))
    (hx : Judges Γ x a) (hu : Judges Γ u (Test.prop (pairOf a b))) :
    Judges Γ (extract a b x u) (Test.prop b) := by
  have k : Judges Γ (shift 1 (Selection.omitted 0).read)
      (.bind .pi (.univ 1) (extractAt (.var 0))) := Selection.omittedTyped.closed 1 Γ
  have s := k.app ha
  rw [← sub_replace,sub_extractAt] at s
  change Judges Γ _ (extractAt a) at s
  have t := s.app hb
  rw [← sub_replace,sub_extractArg,sub_replace,Expr.sub_wk] at t
  exact (t.applyFn hx).applyFn hu

def forward (a b e u : Expr) := Test.pull 1 1 b (Equiv.symm 1 1 a b e) u

theorem forwardTyped (ha : Judges Γ a (.univ 1)) (hb : Judges Γ b (.univ 1))
    (he : Judges Γ e (equivType a b)) (hu : Judges Γ u (Test.prop a)) :
    Judges Γ (forward a b e u) (Test.prop b) :=
  Test.pullTyped hb ha (Equiv.symmTyped ha hb he) hu

def remove (a b x u : Expr) :=
  let c := Expr.one .flat a
  let d := Expr.one .flat b
  extract c d (.one .introFlat x)
    (forward (.one .flat (pairOf a b)) (pairOf c d) (splitFlat 1 a b) u)

theorem removeTyped (ha : Judges (Γ.lock flat) a (.univ 1))
    (hb : Judges (Γ.lock flat) b (.univ 1)) (hx : Judges (Γ.lock flat) x a)
    (hu : Judges Γ u (Test.prop (.one .flat (pairOf a b)))) :
    Judges Γ (remove a b x u) (Test.prop (.one .flat b)) :=
  extractTyped (.flat ha) (.flat hb) (.introFlat hx)
    (forwardTyped (.flat (sameTyped ha hb)) (sameTyped (.flat ha) (.flat hb))
      (splitFlatTyped ha hb) hu)

end RSTT.FlatParameters.SubtypeTest
