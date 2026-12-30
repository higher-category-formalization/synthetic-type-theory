import Foundation

/-!
Exercise dependent motives and the structural theorems at an open J.
-/
namespace Tests.Identity
open RSTT RSTT.Ordinary

variable {S : Signature} {T : Language S} {n m l k : Nat} {B : Base T n} {Γ : Ctx S n m}
  {U : Base T k} {Θ : Ctx S k l} {V : Base T n} {Ω : Ctx S n l}
  {A : Ty S n m} {C : Ty S n (m+2)} {a b d p : Tm S n m}

section
variable (M : IsType B ((Γ.snoc A).snoc (A.fromPoint a)) C)
  (u : HasType B Γ d (C.atPath a (.refl a))) (e : HasType B Γ p (.path A a b))

include M u
example (x : HasType B Γ a A) :
    TmEq B Γ (.inductPath A a C d a (.refl a)) d (C.atPath a (.refl a)) :=
  M.inductPathBeta x u

include e
example {s : Subst S n m k l} (t : Subst.Typed B Γ U Θ s) :
    Derivation U Θ (s.act (.tm (.inductPath A a C d b p) (C.atPath b p))) :=
  (M.inductPath u e).reindex t

example {σ τ : TSub S n m l} (t : Related B Γ V Ω σ τ) :
    TmEq V Ω ((Tm.inductPath A a C d b p).sub σ)
      ((Tm.inductPath A a C d b p).sub τ) ((C.atPath b p).sub σ) :=
  (M.inductPath u e).termCongr t
end

example (x : HasType B Γ a A) : Contr B Γ (.sigma A (A.fromPoint a)) :=
  PathEnd.left.contractible x

example (x : HasType B Γ a A) : Contr B Γ (.sigma A (A.toPoint a)) :=
  PathEnd.right.contractible x

end Tests.Identity
