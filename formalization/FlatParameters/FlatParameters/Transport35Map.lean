import FlatParameters.Transport35

/-! The endpoint of a vertical lift maps the zero fiber to the one fiber. -/
namespace RSTT.FlatParameters.Derivation.Transport35
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap rows arrow slice)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 27000
set_option maxHeartbeats 5300000

/-- The explicit type differs from the inferred one by applications of
the interval lines to their variables. Keep those applications in the API. -/
def checkAt (n : Nat) (t a : Expr) : Option (PLift (∀ Γ, Judges Γ t a)) := do
  let some ⟨b,p⟩ := TT.derive 140 [] t | none
  let some ⟨q⟩ := TT.check (TT.derive 140) [] a (.univ (n+1)) | none
  let some ⟨c⟩ := conversion b a 90 | none
  return ⟨fun Γ => (closed p Γ).conv (closed q Γ) c⟩

private theorem checked {n : Nat} {t a : Expr} (h : (checkAt n t a).isSome) :
    ∀ Γ, Judges Γ t a := ((checkAt n t a).get h).down
theorem chooseTyped0 (Γ : Env) : Judges Γ (choose 0 0) (chosen 0 0) :=
  checked (n:=0) (by decide +kernel) Γ
theorem sendTyped0 (Γ : Env) : Judges Γ (send 0 0) (maps 0 0) :=
  checked (n:=0) (by decide +kernel) Γ
theorem chooseTyped1 (Γ : Env) : Judges Γ (choose 1 0) (chosen 1 0) :=
  checked (n:=1) (by decide +kernel) Γ
theorem sendTyped1 (Γ : Env) : Judges Γ (send 1 0) (maps 1 0) :=
  checked (n:=1) (by decide +kernel) Γ

end RSTT.FlatParameters.Derivation.Transport35
