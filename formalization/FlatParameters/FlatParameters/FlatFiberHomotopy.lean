import FlatParameters.FlatFiberRight

/-! The two homotopies, expressed as dependent functions. -/
namespace RSTT.FlatParameters
open TT LICS.Mode
variable {Γ : Env} {a b f g y : Expr} {i j : Nat}

def homotopyId (a g f : Expr) :=
  Expr.bind .pi a (roundTrip (g.wk 0) (f.wk 0) (.var 0))

theorem homotopyIdTyped (ha : Judges Γ a (.univ i))
    (hg : Judges Γ g (b.fn a)) (hf : Judges Γ f (a.fn b)) :
    Judges Γ (homotopyId a g f) (.univ i) := by
  have t := Judges.pi ha (roundTripTyped (ha.wk a) (hg.wkFn a) (hf.wkFn a) .here)
  rw [Nat.max_self] at t
  exact t

theorem sub_homotopyId (s : Sub) (a g f : Expr) :
    sub s (homotopyId a g f) = homotopyId (sub s a) (sub s g) (sub s f) := by
  simp only [homotopyId, roundTrip, twice, sub, sub_wk]; rfl

theorem wk_homotopyId (a g f : Expr) :
    (homotopyId a g f).wk 0 = homotopyId (a.wk 0) (g.wk 0) (f.wk 0) := by
  rw [wk_subst, wk_subst, wk_subst, wk_subst, sub_homotopyId]

theorem applyHomotopy {l x : Expr} (hl : Judges Γ l (homotopyId a g f)) (hx : Judges Γ x a) :
    Judges Γ (.two .app l x) (roundTrip g f x) := by
  have t := hl.app hx
  simp only [roundTrip, twice, Expr.subst, Expr.sub_wk] at t
  exact t

namespace FlatFiber

def leftLawTerm (i j : Nat) (a b f y : Expr) :=
  Expr.bind .lam (left a f y) (leftPathAt i j (a.wk 0) (b.wk 0) (f.wk 0) (y.wk 0) (.var 0))

def rightLawTerm (i j : Nat) (a b f y : Expr) :=
  Expr.bind .lam (right a f y) (rightPathAt i j (a.wk 0) (b.wk 0) (f.wk 0) (y.wk 0) (.var 0))

variable (ha : Judges (Γ.lock flat) a (.univ i)) (hb : Judges (Γ.lock flat) b (.univ j))
    (hf : Judges (Γ.lock flat) f (a.fn b)) (hy : Judges (Γ.lock flat) y b)
include ha hb hf hy

theorem leftLawTyped :
    Judges Γ (leftLawTerm i j a b f y) (homotopyId (left a f y) (back j a b f y) (forward a f y)) := by
  let d := left a f y
  have v := Judges.here (Γ:=Γ) (a:=left a f y)
  rw [wk_left] at v
  rw [homotopyId, wk_back, wk_forward]
  exact .lam (leftTyped ha hb hf hy)
    (leftPathAtTyped (ha.wkLock d) (hb.wkLock d) (hf.lockFn d) (hy.wkLock d) v)

theorem rightLawTyped :
    Judges Γ (rightLawTerm i j a b f y) (homotopyId (right a f y) (forward a f y) (back j a b f y)) := by
  let d := right a f y
  have v := Judges.here (Γ:=Γ) (a:=right a f y)
  rw [wk_right] at v
  rw [homotopyId, wk_back, wk_forward]
  exact .lam (rightTyped ha hb hf hy)
    (rightPathAtTyped (ha.wkLock d) (hb.wkLock d) (hf.lockFn d) (hy.wkLock d) v)

end FlatFiber
end RSTT.FlatParameters
