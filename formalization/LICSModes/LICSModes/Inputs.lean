import LICSModes.Application

/-!
A lock distinguishes a flat parameter from a free ordinary one. Even
conversion cannot turn an unavailable variable into an admissible input.
-/
namespace RSTT.LICS
open Mode
variable {n : Nat} {Γ : Ctx n}

theorem variable_access {i : Fin n} {T} (h : Derives Γ (.tm (.var i) T)) :
    Γ.use i plain := by
  generalize e : Judg.tm (.var i) T = j at h
  induction h <;> cases e
  case var he => exact he
  case conv ih => exact ih rfl

theorem available (Γ : Ctx n) (A : Expr n) (μ ν : Mode) :
    (∃ T, Derives ((Γ.snoc μ A).lock ν) (.tm (.var 0) T)) ↔ Cell μ ν := by
  constructor
  · rintro ⟨_,d⟩
    have h := variable_access d
    change Cell μ (ν ⋆ plain) at h
    rwa [right] at h
  · exact fun h => ⟨_,.last h _ _⟩

theorem flat_parameter (Γ : Ctx n) (A : Expr n) :
    Derives ((Γ.snoc flat A).lock flat) (.tm (.var 0) (A.ren Fin.succ)) :=
  .last (refl _) _ _

theorem ordinary_blocked (Γ : Ctx n) (A : Expr n) :
    ¬ ∃ T, Derives ((Γ.snoc plain A).lock flat) (.tm (.var 0) T) := by
  rw [available]; decide

def extract (A x : Expr n) := letConst flat A x (.var 0)

theorem extract_typed {A x} (a : Derives (Γ.lock flat) (.ty A))
    (t : Derives Γ (.tm x (.box flat A))) : Derives Γ (.tm (extract A x) A) :=
  letConst_typed a (a.key (bottom plain)) (.last (bottom plain) _ _) t

theorem extract_beta {A x} (a : Derives (Γ.lock flat) (.ty A))
    (t : Derives (Γ.lock flat) (.tm x A)) :
    Derives Γ (.eq (extract A (.intro flat x)) x A) :=
  letConst_beta (v := .var 0) a (a.key (bottom plain)) (.last (bottom plain) _ _) t

end RSTT.LICS
