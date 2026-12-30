import Semantics.Functions

/-!
# A curried J judgment that passes the enlarged fragment check

With a free variable a at the ground type take C(y,p) = Id_{Id(a,y)}(p,p).
The result type mentions both new binders. The certificate uses the actual
Foundation rules, including two ordinary applications and judgmental β.
-/

namespace RSTT.Semantics.Relative.BasedTest
open Ordinary Interpretation

variable {S : Signature} {T : Theory S} {n : Nat} (B : Base T n)
  (w : WF B.cube B.faces)

abbrev Γ : Ctx S n 1 := .snoc .nil .unit
abbrev C : Ty S n 3 := .path (.path .unit (.var 2) (.var 1)) (.var 0) (.var 0)
abbrev result : Ty S n 1 := .jType .unit (.var 0) C
abbrev base : Tm S n 1 := .refl (.refl (.var 0))

def ctx : WFContext B Γ := .snoc (.nil w) (.unitF (.nil w))

def formation : IsType B Γ result := by
  let Y := Derivation.snoc (ctx B w) (.unitF (ctx B w))
  let P := Derivation.pathF (.unitF Y) (.var Y 1) (.var Y 0)
  let Z := Derivation.snoc Y P
  let R := Derivation.pathF (.unitF Z) (.var Z 2) (.var Z 1)
  exact .piF (.unitF (ctx B w)) (.piF P (.pathF R (.var Z 0) (.var Z 0)))

def typed : HasType B Γ (.j result base) result :=
  .idElim (formation B w) (.var (ctx B w) 0) (.introId (.introId (.var (ctx B w) 0)))

def applied : HasType B Γ (.app (.app (.j result base) (.var 0)) (.refl (.var 0)))
    (C.atPath (.var 0) (.refl (.var 0))) :=
  .app (.app (typed B w) (.var (ctx B w) 0)) (.introId (.var (ctx B w) 0))

def compute : TmEq B Γ (.app (.app (.j result base) (.var 0)) (.refl (.var 0))) base
    (C.atPath (.var 0) (.refl (.var 0))) :=
  .jBeta (formation B w) (.var (ctx B w) 0) (.introId (.introId (.var (ctx B w) 0)))

theorem checked :
    WithJ (typed B w) ∧ WithJ (applied B w) ∧ WithJ (compute B w) ∧ ¬Supported (compute B w) := by
  have c : WithJ (ctx B w) := ⟨trivial, trivial⟩
  have y : WithJ (.snoc (ctx B w) (.unitF (ctx B w))) := ⟨c, c⟩
  have p : WithJ (.pathF (.unitF (.snoc (ctx B w) (.unitF (ctx B w))))
      (.var (.snoc (ctx B w) (.unitF (ctx B w))) 1)
      (.var (.snoc (ctx B w) (.unitF (ctx B w))) 0)) := ⟨y, y, y⟩
  have r : WithJ (formation B w) :=
    ⟨rfl, c, rfl, p, ⟨⟨y,p⟩, ⟨y,p⟩, ⟨y,p⟩⟩, ⟨y,p⟩, ⟨y,p⟩⟩
  have t : WithJ (typed B w) := ⟨rfl, r, c, c⟩
  refine ⟨t, ⟨rfl, ⟨rfl, t, c⟩, c⟩, ⟨rfl, r, c, c⟩, ?_⟩
  intro h
  have e : false = true := h.1
  cases e

include w in
theorem interpreted {M : Interpretation S} {G : Ground} {ρ : M.Env n} {γ : Store M G 1}
    (ok : M.Models T) (v : Valid B Γ ρ γ) :
    term ρ γ (.app (.app (.j result base) (.var 0)) (.refl (.var 0))) = term ρ γ base ∧
    member ρ γ (C.atPath (.var 0) (.refl (.var 0))) (term ρ γ base) := by
  have h := soundJ ok (compute B w) (checked B w).2.2.1 v
  exact ⟨h.1, h.1 ▸ h.2⟩

end RSTT.Semantics.Relative.BasedTest
