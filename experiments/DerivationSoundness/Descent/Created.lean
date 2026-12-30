import Descent.Transport
import Descent.Examples

/-! An ordinary substitution creates a redex in a rigid elimination.
The resulting expression has two incomparable domain assignments. -/
namespace RSTT.Descent.Examples
open Ordinary
variable {S : Signature} {T : Theory S} {n m : Nat}
  {B : Base T n} {Γ : Ctx S n m}

abbrev source : Tm S n (m+1) := .app (.var 0) ident

theorem newRedex (w : WFContext B Γ) :
    Rigid (source (S := S) (n := n) (m := m)) ∧
    Nonempty (HasType B (Γ.snoc (.pi arr .unit)) source .unit) ∧
    Step B ((source (m := m)).sub (.one (.lam .unit))) .unit ∧
    Nonempty (Fork B Γ (.lam .unit) (source.sub (.one (.lam .unit)))) := by
  let p := arrType w
  let t := Derivation.piF p (.unitF (.snoc w p))
  let v := Derivation.snoc w t
  let f : HasType B (Γ.snoc (.pi arr .unit)) (.var 0) (.pi arr .unit) := .var v 0
  exact ⟨.app (.var _),⟨.app f (low v)⟩,.pi,⟨application w⟩⟩

end RSTT.Descent.Examples
