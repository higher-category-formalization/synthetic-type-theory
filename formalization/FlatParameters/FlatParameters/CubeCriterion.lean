import FlatParameters.CubePullback

/-! For a map with the two ordinary properties, reduce lifting a
family of targets to lifting every flat instance and one call to Axiom 6. -/
namespace RSTT.FlatParameters.Detection
open TT LICS.Mode
variable {Γ : Env} {a b c f q h e t : Expr}

def liftTest (n : Nat) (a c f q : Expr) := projectionTest n c (pull a c f q)
def liftTests (n : Nat) (a b c f q h e t : Expr) :=
  projectionTests n c (pull a c f q) (pullClosed a b c f q h) (after c e q) t
def liftComplete (a c f q : Expr) := complete c (pull a c f q)
def collect (a c f q : Expr) := continueWith 0 c (pull a c f q)

section
variable (ha : Judges (Γ.lock flat) a (.univ 0)) (hb : Judges (Γ.lock flat) b (.univ 0))
    (hc : Judges (Γ.lock flat) c (.univ 0)) (hf : Judges (Γ.lock flat) f (a.fn b))
    (hq : Judges (Γ.lock flat) q (c.fn b))
    (hh : Judges (Γ.lock flat) h (full a b f))
    (he : Judges (Γ.lock flat) e (embedding a b f))
    (ht : Judges (Γ.lock flat) t (localLifts a c f q))
include ha hb hc hf hq

theorem collectTyped :
    Judges Γ (collect a c f q) ((liftComplete a c f q).fn (Transpose.lifts c a f q)) := by
  have p := (pullTyped ha hb hc hf hq).fromLock
  have k := Transpose.liftsTyped hc.fromLock ha.fromLock hb.fromLock hf.fromLock hq.fromLock
  exact (continueWithTyped hc.fromLock p).conv ((completeTyped hc.fromLock p).fn k)
    (.bind (.refl _) (convWk (liftSections _ _ _ _)))

include hh he ht
theorem liftTestsTyped (n : Nat) :
    Judges Γ (liftTests n a b c f q h e t) (liftTest n a c f q) := by
  have hp := pullTyped ha hb hc hf hq
  have u := ht.conv (supportTyped hc.again hp.again) (pullSupport _ _ _ _)
  exact projectionTestsTyped hc hp (pullClosedTyped ha hb hc hf hq hh)
    (pullUnique ha hb hc hf hq he) u n

theorem liftAfterSeparation {R : Env → Expr → Prop} (sep : Separates R)
    (use : ∀ {Γ : Env} {a b f : Expr}, Judges Γ f (a.fn b) → R Γ a → R Γ b) :
    R Γ (Transpose.lifts c a f q) := by
  have hp := pullTyped ha hb hc hf hq
  exact use (collectTyped ha hb hc hf hq)
    (sep (Display.totalTyped hc hp) hc (Display.fstTyped hc hp)
      (fun n => ⟨_,liftTestsTyped ha hb hc hf hq hh he ht n⟩))

end
end RSTT.FlatParameters.Detection
