import FlatParameters.TotalReflection

/-! Restriction of componentwise invertibility to flat points.
Only the base is required to be available under a flat lock. -/
namespace RSTT.FlatParameters.Derivation.TotalReflection
open TT TT.Form
set_option maxRecDepth 24000
set_option maxHeartbeats 4800000

def flatRule (x : Form) := family x fun a b f =>
  arr (invertibleTotal x a b f)
    (all (flat x) fun j => atPoint a b f (unary .out j))
def restrict (i : Nat) (x : Form) := lam (rule i) fun k =>
  lam (arr x (U 0)) fun a => lam (arr x (U 0)) fun b =>
  lam (maps x a b) fun f => lam (invertibleTotal x a b f) fun e =>
  lam (flat x) fun j =>
    let p := app (app (app (app (app k x) a) b) f) e
    app p (unary .out j)
def scope (i : Nat) := Scope.empty.snoc .flat (.univ i)
def test (i : Nat) :=
  check (search 100) (scope i) (embed (restrict i (free 0) 1)) (arr (rule i) (flatRule (free 0)) 1)
theorem testSmall : (test 0).isSome := by unfold test; decide +kernel
theorem testLarge : (test 1).isSome := by unfold test; decide +kernel

theorem fits (Γ : Env) (i : Nat) : Rises 0 (scope i).env (Γ.snoc .flat (.univ i)) := by
  intro n ρ a h
  cases n with
  | zero =>
    obtain ⟨rfl,p⟩ := Env.entry_zero.mp h
    exact Env.entry_zero.mpr ⟨by simp [shift, Expr.wk],p⟩
  | succ n =>
    obtain ⟨_,e,_⟩ := Env.entry_succ.mp h
    cases e.1

def atFlat (i : Nat) := Expr.two .app (restrict i (free 0) 1) (op i)
theorem atFlatSmall (Γ : Env) :
    Judges (Γ.snoc .flat (.univ 0)) (atFlat 0) (flatRule (free 0) 1) := by
  have h := ((test 0).get testSmall).down
  rw [raw_embed] at h
  have k := h (fits Γ 0)
  exact k.app (smallTyped _)
theorem atFlatLarge (Γ : Env) :
    Judges (Γ.snoc .flat (.univ 1)) (atFlat 1) (flatRule (free 0) 1) := by
  have h := ((test 1).get testLarge).down
  rw [raw_embed] at h
  have k := h (fits Γ 1)
  exact k.app (largeTyped _)

def flatOp (i : Nat) (x : Expr) := Expr.subst 0 x (atFlat i)
def flatAt (x : Expr) := Expr.subst 0 x (flatRule (free 0) 1)

theorem flatSmall {Γ : Env} {x : Expr} (hx : Judges (Γ.lock .flat) x (.univ 0)) :
    Judges Γ (flatOp 0 x) (flatAt x) := (atFlatSmall Γ).inst hx
theorem flatLarge {Γ : Env} {x : Expr} (hx : Judges (Γ.lock .flat) x (.univ 1)) :
    Judges Γ (flatOp 1 x) (flatAt x) := (atFlatLarge Γ).inst hx

end RSTT.FlatParameters.Derivation.TotalReflection
