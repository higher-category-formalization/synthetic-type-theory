import FlatParameters.WalkingEvaluate

/-! A reduction for the walking-extension reading of LICS Lemma 12.
The two remaining ordinary hypotheses concern restriction into D.
They are not assumed for the transformation or the functor category. -/
namespace RSTT.FlatParameters.Walking
open TT Detection LICS.Mode
variable {Γ : Env} {w c d r α h e t z : Expr}

def close (w c d r α : Expr) :=
  let s := components w c d r α
  Expr.bind .lam s (assembleAll (w.wk 0) (c.wk 0) (d.wk 0) (r.wk 0) (α.wk 0) (.var 0))
def mapFull (w d r : Expr) := full (w.fn d) d.power (restrict w d r)
def mapEmbedding (w d r : Expr) := embedding (w.fn d) d.power (restrict w d r)
def test (n : Nat) (w c d r α : Expr) := liftTest n (w.fn d) c (restrict w d r) (component c α)
def tests (n : Nat) (w c d r α h e t : Expr) :=
  liftTests n (w.fn d) d.power c (restrict w d r) (component c α) h e t
def required (w c d r α : Expr) :=
  liftComplete (w.fn d) c (restrict w d r) (component c α)
def finish (w c d r α : Expr) :=
  after (required w c d r α) (close w c d r α)
    (collect (w.fn d) c (restrict w d r) (component c α))

theorem closeTyped (hw : Judges Γ w (.univ 0)) (hc : Judges Γ c (.univ 0))
    (hd : Judges Γ d (.univ 0)) (hr : Judges Γ r (I.fn w))
    (hα : Judges Γ α (c.fn d).power) :
    Judges Γ (close w c d r α) ((components w c d r α).fn (total w c d r α)) := by
  let s := components w c d r α
  have v := Transpose.liftsTyped hc (hw.fn hd) hd.power (restrictTyped hw hd hr)
    (componentTyped hc hα)
  have u := Judges.here (Γ:=Γ) (a:=components w c d r α)
  rw [wk_components] at u
  rw [Expr.fn,wk_total]
  exact .lam v (assembleAllTyped (hw.wk s) (hc.wk s) (hd.wk s) (hr.wkFn s) (wkArrow hα s) u)

section
variable (hw : Judges (Γ.lock flat) w (.univ 0)) (hc : Judges (Γ.lock flat) c (.univ 0))
    (hd : Judges (Γ.lock flat) d (.univ 0)) (hr : Judges (Γ.lock flat) r (I.fn w))
    (hα : Judges (Γ.lock flat) α (c.fn d).power)
    (hh : Judges (Γ.lock flat) h (mapFull w d r))
    (he : Judges (Γ.lock flat) e (mapEmbedding w d r))
    (ht : Judges (Γ.lock flat) t (flatComponents w c d r α))
include hw hc hd hr hα

theorem finishTyped : Judges Γ (finish w c d r α) ((required w c d r α).fn (total w c d r α)) := by
  have f := restrictTyped hw hd hr
  have q := componentTyped hc hα
  have p := pullTyped (hw.fn hd) hd.power hc f q
  exact (completeTyped hc p).fromLock.after
    (closeTyped hw.fromLock hc.fromLock hd.fromLock hr.fromLock hα.fromLock)
    (collectTyped (hw.fn hd) hd.power hc f q)

include hh he ht
theorem testsTyped (n : Nat) :
    Judges Γ (tests n w c d r α h e t) (test n w c d r α) :=
  liftTestsTyped (hw.fn hd) hd.power hc (restrictTyped hw hd hr)
    (componentTyped hc hα) hh he ht n

theorem afterSeparation {R : Env → Expr → Prop} (sep : Separates R)
    (use : ∀ {Γ : Env} {a b f : Expr}, Judges Γ f (a.fn b) → R Γ a → R Γ b) :
    R Γ (total w c d r α) :=
  use (closeTyped hw.fromLock hc.fromLock hd.fromLock hr.fromLock hα.fromLock)
    (liftAfterSeparation (hw.fn hd) hd.power hc (restrictTyped hw hd hr)
      (componentTyped hc hα) hh he ht sep use)

end

theorem evaluateEdge (hc : Judges (Γ.lock flat) c (.univ 0))
    (hd : Judges (Γ.lock flat) d (.univ 0)) (hα : Judges (Γ.lock flat) α (c.fn d).power)
    (hz : Judges Γ z (total object c d edge α)) :
    Judges Γ (evaluateAll object c d edge α z) (flatComponents object c d edge α) :=
  evaluateAllTyped (objectTyped _) hc hd (edgeTyped _) hα hz

theorem lemma12Reduction (hc : Judges (Γ.lock flat) c (.univ 0))
    (hd : Judges (Γ.lock flat) d (.univ 0)) (hα : Judges (Γ.lock flat) α (c.fn d).power)
    (hh : Judges (Γ.lock flat) h (mapFull object d edge))
    (he : Judges (Γ.lock flat) e (mapEmbedding object d edge))
    (ht : Judges (Γ.lock flat) t (flatComponents object c d edge α)) :
    (∀ n, Judges Γ (tests n object c d edge α h e t) (test n object c d edge α)) ∧
      Judges Γ (finish object c d edge α)
        ((required object c d edge α).fn (total object c d edge α)) :=
  ⟨testsTyped (objectTyped _) hc hd (edgeTyped _) hα hh he ht,
    finishTyped (objectTyped _) hc hd (edgeTyped _) hα⟩

end RSTT.FlatParameters.Walking
