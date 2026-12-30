import Descent.Soundness
import Descent.Spines
import Descent.Reduction
import Descent.Examples

/-!
# Using common reducts before establishing global tree independence

The target computation law is existential in the reduct's derivation.
It cannot infer tree independence by forcing two derivations on the
right to have equal interpretations.
-/
namespace RSTT.Descent
open Ordinary Semantics Classifying
universe o h t s
variable {S : Signature} {T : Theory S} {M : CwF.{o,h,t,s}}
  {n m : Nat} {B : Base T n} {Γ : Ctx S n m} {A C P : Ty S n m}
  {a b c : Tm S n m}

namespace Coordinates
variable {D : Coordinates T M}


theorem Equations.computes (L : D.Equations) : D.Computes := by
  intro _ _ _ _ _ _ _ r x w
  obtain ⟨e⟩ := r.subject x
  exact ⟨e.regular.out.2.2, L.terms e w x _⟩

namespace Heads
variable (H : D.Heads)
include H

theorem toUnit {A : Ty S n m} (x : HasType B Γ .unit A) (w : WFContext B Γ) :
    D.Aligned x (.unit w) :=
  match x with
  | .unit _ => H.unit _ _
  | .conv x e => H.toCasts.left e (toUnit x w)

theorem atUnit : D.AtTerm B Γ .unit := by
  intro A x y w
  let t := Rigid.reveal x
  have p := H.toUnit x w A (.tyRefl x.regular.out) t w
  have q := H.toUnit y w A (.tyRefl y.regular.out) t w
  exact (H.identity x w).symm.trans (p.trans (q.symm.trans (H.identity y w)))

/-- The four explicit examples all compute to unit. Their denotations
are independent of the typing tree using only head and computation
laws. No ambiguous elimination law is required here. -/
theorem examples (L : D.Computes) :
    D.AtTerm B Γ (.app (.lam .unit) Examples.ident) ∧
    D.AtTerm B Γ (.fst (.pair .unit Examples.ident)) ∧
    D.AtTerm B Γ (.snd (.pair Examples.ident .unit)) ∧
    D.AtTerm B Γ (.eval Examples.sectionTerm .unit) := by
  exact ⟨L.back .pi H.atUnit, L.back .fstPair H.atUnit,
    L.back .sndPair H.atUnit, L.back .ext H.atUnit⟩

end Heads

end Coordinates
end RSTT.Descent
