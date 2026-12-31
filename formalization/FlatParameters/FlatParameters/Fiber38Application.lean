import FlatParameters.Fiber38Bridge
import FlatParameters.Edge38
import FlatParameters.HomEndpoints

/-! Instantiate the fixed-endpoint embedding at the actual
interval. Keep the large type, decoder and action open. -/
namespace RSTT.FlatParameters.Derivation.Fiber38
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 36000
set_option maxHeartbeats 6400000
set_option pp.maxSteps 2000

open HomEndpoints (separate sub_separate)
namespace Apply

def interval (v : Expr) :=
  Expr.two .app (evaluate v (.basic .interval) (.basic .lo)) (.basic .hi)
def eval (t d m a b : Expr) :=
  evaluate (.two .app (evaluate (interval (rawMap 0)) t d) m) a b
def arrows (d a b : Expr) := (Expr.two .app d a).fn (.two .app d b)
def acts (t d : Expr) := Expr.bind .pi t.power
  (arrows (d.wk 0) (.two .app (.var 0) (.basic .lo)) (.two .app (.var 0) (.basic .hi)))
def recordMap (t d m : Expr) := Expr.bind .lam t.power
  (Diagram38.record (.two .app (d.wk 0) (.two .app (.var 0) (.basic .lo)))
    (.two .app (d.wk 0) (.two .app (.var 0) (.basic .hi))) (Display.eval m))
def records (t d m : Expr) := Detection.embedding t.power Diagram38.arrowType (recordMap t d m)
def last (t d m a b : Expr) := Detection.embedding (separate t a b)
  (arrows d a b) (eval t d m a b)
def firstEnd (t d m a : Expr) :=
  Expr.bind .pi t (last (t.wk 0) (d.wk 0) (m.wk 0) (a.wk 0) (.var 0))
def bothEnds (t d m : Expr) :=
  Expr.bind .pi t (firstEnd (t.wk 0) (d.wk 0) (m.wk 0) (.var 0))
def required (t d m : Expr) :=
  (Detection.embedding t (.univ 0) d).fn ((records t d m).fn (bothEnds t d m))
def giveAction (t d : Expr) :=
  Expr.bind .pi (acts t d) (required (t.wk 0) (d.wk 0) (.var 0))
def giveDecoder (t : Expr) :=
  Expr.bind .pi (t.fn (.univ 0)) (giveAction (t.wk 0) (.var 0))

theorem ruleTyped (Γ : Env) :
    Judges Γ (interval publicOp) (.bind .pi (.univ 1) (giveDecoder (.var 0))) :=
  (((publicTyped.closed 0 Γ).app (.basic .interval)).app (.basic .lo)).app (.basic .hi)

theorem sub_arrows (s : Sub) (d a b : Expr) :
    sub s (arrows d a b) = arrows (sub s d) (sub s a) (sub s b) := by
  simp only [arrows,sub_fn,sub]
theorem sub_acts (s : Sub) (t d : Expr) : sub s (acts t d) = acts (sub s t) (sub s d) := by
  simp only [acts,sub,sub_arrows,sub_wk,Expr.power,sub_fn]
  rfl
theorem sub_records (s : Sub) (t d m : Expr) :
    sub s (records t d m) = records (sub s t) (sub s d) (sub s m) := by
  simp only [records,Detection.sub_embedding,recordMap,Display.eval,sub,Diagram38.sub_record,
    sub_wk,Expr.power,sub_fn]
  rfl
theorem rawTyped : Judges .empty (rawMap 0) (rawType 0) := mapChecked.closed 0 .empty
theorem sub_eval (s : Sub) (t d m a b : Expr) :
    sub s (eval t d m a b) = eval (sub s t) (sub s d) (sub s m) (sub s a) (sub s b) := by
  simp only [eval,evaluate,interval,sub,constSub _ rawTyped]
theorem sub_last (s : Sub) (t d m a b : Expr) :
    sub s (last t d m a b) = last (sub s t) (sub s d) (sub s m) (sub s a) (sub s b) := by
  rw [last,Detection.sub_embedding,sub_separate,sub_arrows,sub_eval]; rfl
theorem sub_firstEnd (s : Sub) (t d m a : Expr) :
    sub s (firstEnd t d m a) = firstEnd (sub s t) (sub s d) (sub s m) (sub s a) := by
  simp only [firstEnd,sub,sub_last,sub_wk]; rfl
theorem sub_bothEnds (s : Sub) (t d m : Expr) :
    sub s (bothEnds t d m) = bothEnds (sub s t) (sub s d) (sub s m) := by
  simp only [bothEnds,sub,sub_firstEnd,sub_wk]; rfl
theorem sub_required (s : Sub) (t d m : Expr) :
    sub s (required t d m) = required (sub s t) (sub s d) (sub s m) := by
  simp only [required,sub_fn,Detection.sub_embedding,sub_records,sub_bothEnds,sub]
theorem sub_giveAction (s : Sub) (t d : Expr) :
    sub s (giveAction t d) = giveAction (sub s t) (sub s d) := by
  simp only [giveAction,sub,sub_acts,sub_required,sub_wk]; rfl
theorem sub_giveDecoder (s : Sub) (t : Expr) :
    sub s (giveDecoder t) = giveDecoder (sub s t) := by
  simp only [giveDecoder,sub,sub_fn,sub_giveAction,sub_wk]; rfl

variable {Γ : Env} {t d m a b h e : Expr}
theorem atAction (ht : Judges Γ t (.univ 1)) (hd : Judges Γ d (t.fn (.univ 0)))
    (hm : Judges Γ m (acts t d)) :
    Judges Γ (.two .app (evaluate (interval publicOp) t d) m) (required t d m) := by
  have k := (ruleTyped Γ).app ht
  rw [← sub_replace,sub_giveDecoder] at k
  change Judges _ _ (giveDecoder t) at k
  have w := k.app hd
  rw [← sub_replace,sub_giveAction,sub_replace,Expr.sub_wk] at w
  change Judges _ _ (giveAction t d) at w
  have z := w.app hm
  simp only [← sub_replace,sub_required] at z
  simp only [sub_replace,Expr.sub_wk] at z
  exact z

theorem atEnds (ht : Judges Γ t (.univ 1)) (hd : Judges Γ d (t.fn (.univ 0)))
    (hm : Judges Γ m (acts t d)) (hh : Judges Γ h (Detection.embedding t (.univ 0) d))
    (he : Judges Γ e (records t d m)) (ha : Judges Γ a t) (hb : Judges Γ b t) :
    ∃ k, Judges Γ k (last t d m a b) := by
  have u := (((atAction ht hd hm).applyFn hh).applyFn he).app ha
  rw [← sub_replace,sub_firstEnd] at u
  simp only [sub_replace,Expr.sub_wk] at u
  change Judges _ _ (firstEnd t d m a) at u
  have v := u.app hb
  rw [← sub_replace,sub_last] at v
  simp only [sub_replace,Expr.sub_wk] at v
  exact ⟨_,v⟩

end Apply
end RSTT.FlatParameters.Derivation.Fiber38
