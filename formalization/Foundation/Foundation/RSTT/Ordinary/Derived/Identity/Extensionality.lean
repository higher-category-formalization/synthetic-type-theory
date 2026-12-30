import Foundation.RSTT.Ordinary.Derived.Identity.Homotopy
import Foundation.RSTT.Ordinary.Derived.Identity.Total

/-!
# RS v5 Proposition 4.8

Apply the contractible-totals criterion to (4.7) itself. In part (ii)
the first component of the center of the homotopy fiber is the desired
path. The second component records its propositional computation.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S} {n m l : Nat}
  {B : Base T n} {Γ : Ctx S n m} {I : Cube S} {φ ψ : Shape I}
  {X : Ty S (n+1) m} {a b e : Tm S (n+1) m} {f g p : Tm S n m}

namespace Relative

/-- 4.8(i). Every homotopy fiber of the canonical map is contractible. -/
def happlyEquiv (u : HasType B Γ f (.ext φ ψ X a)) (v : HasType B Γ g (.ext φ ψ X a))
    (ax : Witness B Γ (premise φ ψ X a f)) :
    Witness B Γ ((Ty.path (.ext φ ψ X a) f g).isEquiv (homotopy φ ψ X a f g)
      (happly φ ψ X a f g)) := by
  rw [← family_inst]
  exact Total.pathMapEquiv (total u ax) u (constantTyped u) v

/-- A pointwise right inverse with a path of relative homotopies. -/
def liftHomotopy (u : HasType B Γ f (.ext φ ψ X a)) (v : HasType B Γ g (.ext φ ψ X a))
    (ax : Witness B Γ (premise φ ψ X a f)) (r : HasType B Γ p (homotopy φ ψ X a f g)) :
    Σ q : Path B Γ (.ext φ ψ X a) f g,
      Path B Γ (homotopy φ ψ X a f g) (.app (happly φ ψ X a f g) q.term) p :=
  (happlyEquiv u v ax).preimage r

/-- 4.8(ii). The input has reflexivity as its prescribed boundary. -/
def funext (u : HasType B Γ f (.ext φ ψ X a)) (v : HasType B Γ g (.ext φ ψ X a))
    (ax : Witness B Γ (premise φ ψ X a f)) (r : HasType B Γ p (homotopy φ ψ X a f g)) :
    Path B Γ (.ext φ ψ X a) f g :=
  (liftHomotopy u v ax r).1

end Relative

end RSTT.Ordinary
