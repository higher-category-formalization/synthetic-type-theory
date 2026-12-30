import FlatParameters.PromotionCover

/-! Descend along the label-forgetting map to the original homotopy fiber. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Restricted
open TT Script Sorting
set_option maxRecDepth 24000
set_option maxHeartbeats 4300000

def fiberLaw (n : Nat) := data n piT fun t b r d _ _ _ _ =>
  piT b fun y => arr (app d y) (contr (fiberT t r y))

def reflect (n : Nat) := lam (conclusion n) fun e => lam (Vertical.reflectionType n) fun take =>
  data n lam fun t b r d h f l k =>
  lam b fun y => lam (app d y) fun w =>
    let z := pair (Vertical.full b d) y w
    let q := bin (bin (bin (bin e t b) r d) h f) l k
    bin (bin (bin take t b) r d) z (app q z)
def reflectArgs (n : Nat) := arr (conclusion n) (arr (Vertical.reflectionType n) (fiberLaw n))

theorem reflectChecked : Every .empty (reflect 0).read (reflectArgs 0).read :=
  verified (t := reflect 0) (a := reflectArgs 0) 80 (by unfold derivable; decide +kernel)

def reflectOp := evaluate (reflect 0).read coveredOp Vertical.reflectProof.read
theorem reflectReady (Γ : Env) : Judges Γ reflectOp (fiberLaw 0).read := by
  have v : Judges Γ (reflect 0).read (reflectArgs 0).read := reflectChecked.closed 0 Γ
  exact (v.app (coveredReady Γ)).app (Vertical.reflectTyped.closed 0 Γ)

end RSTT.FlatParameters.Derivation.Promotion.Restricted
