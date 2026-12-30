import FlatParameters.MarkedAccess

/-! Read both the extension and its unit by specializing the rule
at the identity line and the initial vertex. -/
namespace RSTT.FlatParameters.Derivation.MarkedAccessClient
open TT TT.Form

def package (z d : Form) := Form.sum (arr (arr z d) d) fun r =>
  all d fun x => eq (app r (lam z fun _ => x)) x
def need (k : Form) := all I fun i => arr (eq (app k i) lo)
  (all (U 0) fun d => arr (TT.simplicial d) (package (eq (app k lo) lo) d))

example (Γ : Env) : Judges (Γ.lock LICS.Mode.flat) MarkedRows.gateOp
    (arr GluingHorn.LocalCut.localUnary (all (arr I I) need) 0) :=
  MarkedRows.gateTyped _

def lower := all (U 0) fun d =>
  arr (TT.simplicial d) (package (eq (app (lam I id) lo) lo) d)
example {Γ : Env} {v : Expr} (hv : Judges Γ v (GluingHorn.LocalCut.localUnary 0)) :
    ∃ t, Judges Γ t (lower 0) := by
  have z : Judges Γ (lo 0) (I 0) := .basic .lo
  have h : Judges Γ (lam I id 0) (arr I I 0) := .lam (.basic .interval) .here
  have p := Judges.ident (Judges.basic (g:=Γ) .interval) (h.app z) z
  have q := z.refl.conv p (.two (.symm .beta) (.refl _))
  have k := (((MarkedRows.gateTyped Γ).app hv).app h).app z
  exact ⟨_,k.app q⟩
end RSTT.FlatParameters.Derivation.MarkedAccessClient
