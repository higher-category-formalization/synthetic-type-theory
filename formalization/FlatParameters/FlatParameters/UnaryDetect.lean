import FlatParameters.UnaryPower

/-! In the large universe the flat tests of an embedding require
only a lift of the fresh flat cube, with its projection path. -/
namespace RSTT.FlatParameters.Detection
open TT LICS.Mode Transpose
set_option maxRecDepth 22000
set_option maxHeartbeats 2500000
variable {Γ : Env} {a b f e z : Expr}

def step (a b f : Expr) :=
  (embedding a b f).fn (embedding a.power b.power (powMap a f))
def arrowLevel (a b : Expr) := Expr.bind .pi (a.fn b) (step (a.wk 0) (b.wk 0) (.var 0))
def sourceLevel (a : Expr) := Expr.bind .pi (.univ 1) (arrowLevel (a.wk 0) (.var 0))

theorem sub_step (s : Sub) (a b f : Expr) :
    sub s (step a b f) = step (sub s a) (sub s b) (sub s f) := by
  simp only [step,sub_embedding,sub_fn,Expr.power,sub_powMap,sub]
theorem sub_arrowLevel (s : Sub) (a b : Expr) :
    sub s (arrowLevel a b) = arrowLevel (sub s a) (sub s b) := by
  simp only [arrowLevel,sub,sub_fn,sub_step,sub_wk]; rfl
theorem sub_sourceLevel (s : Sub) (a : Expr) :
    sub s (sourceLevel a) = sourceLevel (sub s a) := by
  simp only [sourceLevel,sub,sub_arrowLevel,sub_wk]; rfl

def largePower (a b f e : Expr) :=
  evaluate (evaluate (.two .app Derivation.SmallPower.proof I) a b) f e

theorem largePowerTyped (ha : Judges Γ a (.univ 1)) (hb : Judges Γ b (.univ 1))
    (hf : Judges Γ f (a.fn b)) (he : Judges Γ e (embedding a b f)) :
    Judges Γ (largePower a b f e) (embedding a.power b.power (powMap a f)) := by
  have t : Judges Γ (.two .app Derivation.SmallPower.proof I)
      (.bind .pi (.univ 1) (sourceLevel (.var 0))) :=
    (Derivation.SmallPower.proofTyped Γ).app (.basic .interval)
  have u := t.app ha
  rw [← sub_replace,sub_sourceLevel] at u
  change Judges Γ _ (sourceLevel a) at u
  have v := u.app hb
  rw [← sub_replace,sub_arrowLevel,sub_replace,Expr.sub_wk] at v
  change Judges Γ _ (arrowLevel a b) at v
  have w := v.app hf
  rw [← sub_replace,sub_step,sub_replace,Expr.sub_wk,sub_replace,Expr.sub_wk] at w
  exact w.applyFn he

def largeCube : Nat → Expr → Expr → Expr → Expr → Expr
| 0, _, _, _, e => e
| n + 1, a, b, f, e => largeCube n a.power b.power (powMap a f) (largePower a b f e)

theorem largeCubeTyped (n : Nat) (ha : Judges Γ a (.univ 1)) (hb : Judges Γ b (.univ 1))
    (hf : Judges Γ f (a.fn b)) (he : Judges Γ e (embedding a b f)) :
    Judges Γ (largeCube n a b f e) (embedding (cubes n a) (cubes n b) (act n a f)) := by
  induction n generalizing a b f e with
  | zero => exact he
  | succ n ih => exact ih ha.power hb.power (powerAction ha hf) (largePowerTyped ha hb hf he)

def face (n : Nat) (a f : Expr) := fiber ((cubes n a).wk 0) ((act n a f).wk 0) (.var 0)
def fresh (Γ : Env) (n : Nat) (b : Expr) := (Γ.lock flat).snoc flat (cubes n b)

def liftingTest (n : Nat) (a b f e z : Expr) := flatEquiv 1 1 (cubes n a) (cubes n b)
  (act n a f) (largeCube n a b f e) (FlatPi.lam (cubes n b) z)

theorem liftingTestTyped (n : Nat) (ha : Judges (Γ.lock flat) a (.univ 1))
    (hb : Judges (Γ.lock flat) b (.univ 1)) (hf : Judges (Γ.lock flat) f (a.fn b))
    (he : Judges (Γ.lock flat) e (embedding a b f))
    (hz : Judges (fresh Γ n b) z (face n a f)) :
    Judges Γ (liftingTest n a b f e z) (test n a b f) := by
  have u := cubesTyped n ha
  have v := cubesTyped n hb
  have w := actTyped n ha hf
  exact flatEquivTyped u v w (largeCubeTyped n ha hb hf he)
    (FlatPi.lamTyped v.again (fiberAtTop u.again v.again w.again) hz)

def SeparatesAt (i : Nat) (R : Env → Expr → Prop) :=
  ∀ {Γ : Env} {a b f : Expr},
    Judges (Γ.lock flat) a (.univ i) → Judges (Γ.lock flat) b (.univ i) →
    Judges (Γ.lock flat) f (a.fn b) →
    (∀ n : Nat, ∃ t, Judges Γ t (test n a b f)) → R Γ (invertible a b f)

theorem sameRule (R) : SeparatesAt 0 R ↔ Separates R := Iff.rfl

theorem detectLarge {R : Env → Expr → Prop} (sep : SeparatesAt 1 R)
    (ha : Judges (Γ.lock flat) a (.univ 1))
    (hb : Judges (Γ.lock flat) b (.univ 1)) (hf : Judges (Γ.lock flat) f (a.fn b))
    (he : Judges (Γ.lock flat) e (embedding a b f))
    (lifts : ∀ n, ∃ z, Judges (fresh Γ n b) z (face n a f)) : R Γ (invertible a b f) := by
  apply sep ha hb hf
  intro n
  obtain ⟨z, hz⟩ := lifts n
  exact ⟨_, liftingTestTyped n ha hb hf he hz⟩

end RSTT.FlatParameters.Detection
