import Multimodal
open RSTT.Modal RSTT.Modal.Tag

example (Γ : Scope n) : Access ((Γ.snoc flat).lock flat) (.var 0) := introduced (refl _)
example (Γ : Scope n) : ¬ Access ((Γ.snoc plain).lock flat) (.var 0) := inaccessible
example (Γ : Scope n) : Access ((Γ.snoc flat).lock plain) (.var 0) :=
  introduced (μ := flat) (ν := plain) trivial

example {Γ : Scope n} {v : Expr (n+1)} {x : Expr n}
    (hx : Access ((Γ.lock flat).lock flat) x)
    (hv : Access (Γ.snoc flat) v) : Access Γ (v.sub (single x)) :=
  Step.modal.preserves (.letMod (B := .atom 0) (μ := flat) (ν := flat) .atom (.intro hx) hv)
