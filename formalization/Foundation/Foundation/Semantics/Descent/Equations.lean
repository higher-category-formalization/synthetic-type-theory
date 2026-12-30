import Foundation.Semantics.Descent.Assignment
import Foundation.Semantics.Descent.Congruence
import Foundation.Semantics.Descent.Covers
import Foundation.Semantics.Descent.Motive

/-!
# Local equations sufficient for the complete ordinary calculus

The nonbinding congruences and the Figure 3 consequences were proved
earlier. The residual operations include the constructors that bind
variables or points. In particular the J operation receives an actual
equality of its two motives interpreted over the left telescope.
-/
namespace RSTT.Descent
open Ordinary Semantics Classifying
universe o h t s
variable {S : Signature} {T : Language S} {M : CwF.{o,h,t,s}}
  {n m : Nat} {B : Base T n} {Γ : Ctx S n m} {A C P : Ty S n m}
  {a b c : Tm S n m}

namespace Coordinates
variable {D : Coordinates T M}


structure Equations (D : Coordinates T M) : Prop extends D.Covers where
  signature : Nonempty T.Valid
  path : ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {A C a b a' b'},
    TyEq B Γ A C → TmEq B Γ a a' A → TmEq B Γ b b' A →
    D.TypeEq B Γ A C → D.TermEq B Γ a a' A → D.TermEq B Γ b b' A →
    D.TypeEq B Γ (.path A a b) (.path C a' b')
  pi : ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {A C P Q},
    TyEq B Γ A C → TyEq B (Γ.snoc A) P Q →
    D.TypeEq B Γ A C → D.TypeEq B (Γ.snoc A) P Q → D.TypeEq B Γ (.pi A P) (.pi C Q)
  sigma : ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {A C P Q},
    TyEq B Γ A C → TyEq B (Γ.snoc A) P Q →
    D.TypeEq B Γ A C → D.TypeEq B (Γ.snoc A) P Q → D.TypeEq B Γ (.sigma A P) (.sigma C Q)
  ext : ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {I : Cube S} {φ ψ : Shape I} {P Q a b},
    Shape.Inclusion T φ ψ → WFContext B Γ →
    TyEq (B.over ψ) (Γ.ps .weaken) P Q → TmEq (B.over φ) (Γ.ps .weaken) a b P →
    D.TypeEq (B.over ψ) (Γ.ps .weaken) P Q → D.TermEq (B.over φ) (Γ.ps .weaken) a b P →
    D.TypeEq B Γ (.ext φ ψ P a) (.ext φ ψ Q b)

  lam : ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {A b c P},
    IsType B Γ A → TmEq B (Γ.snoc A) b c P → D.TermEq B (Γ.snoc A) b c P →
    D.TermEq B Γ (.lam b) (.lam c) (.pi A P)
  extLam : ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {I : Cube S} {φ ψ : Shape I} {P a b c},
    Shape.Inclusion T φ ψ → WFContext B Γ →
    IsType (B.over ψ) (Γ.ps .weaken) P → HasType (B.over φ) (Γ.ps .weaken) a P →
    TmEq (B.over ψ) (Γ.ps .weaken) b c P → TmEq (B.over φ) (Γ.ps .weaken) b a P →
    D.TermEq (B.over ψ) (Γ.ps .weaken) b c P → D.TermEq (B.over φ) (Γ.ps .weaken) b a P →
    D.TermEq B Γ (.extLam ψ b) (.extLam ψ c) (.ext φ ψ P a)

  /-- The right term is interpreted at its own type. The conclusion only
  concerns the two canonical elimination trees. -/
  j : ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {A A' a a' P P' d d'}
    (u : TyEq B Γ (Ty.jType A a P) (Ty.jType A' a' P'))
    (e : TyEq B Γ A A') (v : TmEq B Γ a a' A)
    (r : TyEq B Γ (Ty.atPath P a (.refl a)) (Ty.atPath P' a' (.refl a')))
    (t : TmEq B Γ d d' (Ty.atPath P a (.refl a))),
    D.TypeEq B ((Γ.snoc A).snoc (.path (A.sub TSub.shift) (a.sub TSub.shift) (.var 0))) P P' →
    D.TypeEq B Γ A A' → D.TermEq B Γ a a' A →
    D.TypeEq B Γ (Ty.atPath P a (.refl a)) (Ty.atPath P' a' (.refl a')) →
    D.TermEq B Γ d d' (Ty.atPath P a (.refl a)) →
    ∀ w : WFContext B Γ,
    D.val (sectionAt w (.idElim u.regular.out.1 v.regular.out.2.1 t.regular.out.2.1)) =
    D.val (sectionAt w (.idElim u.regular.out.2 (.conv v.regular.out.2.2 e)
      (.conv t.regular.out.2.2 r)))

  jBeta : ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {A a P d},
    IsType B Γ (Ty.jType A a P) → HasType B Γ a A → HasType B Γ d (Ty.atPath P a (.refl a)) →
    D.TermEq B Γ (.app (.app (.j (Ty.jType A a P) d) a) (.refl a)) d (Ty.atPath P a (.refl a))
  piBeta : ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {A a P b},
    IsType B Γ A → HasType B (Γ.snoc A) b P → HasType B Γ a A →
    D.TermEq B Γ (.app (.lam b) a) (b.sub (TSub.one a)) (P.sub (TSub.one a))
  piEta : ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {A P f},
    HasType B Γ f (.pi A P) →
    D.TermEq B Γ f (.lam (.app (f.sub TSub.shift) (.var 0))) (.pi A P)
  fstBeta : ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {A a P b},
    IsType B Γ A → IsType B (Γ.snoc A) P → HasType B Γ a A →
    HasType B Γ b (P.sub (TSub.one a)) → D.TermEq B Γ (.fst (.pair a b)) a A
  sndBeta : ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {A a P b},
    IsType B Γ A → IsType B (Γ.snoc A) P → HasType B Γ a A →
    HasType B Γ b (P.sub (TSub.one a)) →
    TyEq B Γ (P.sub (TSub.one (.fst (.pair a b)))) (P.sub (TSub.one a)) →
    D.TypeEq B Γ (P.sub (TSub.one (.fst (.pair a b)))) (P.sub (TSub.one a)) →
    D.TermEq B Γ (.snd (.pair a b)) b (P.sub (TSub.one a))
  sigmaEta : ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {A P z},
    HasType B Γ z (.sigma A P) → D.TermEq B Γ z (.pair (.fst z) (.snd z)) (.sigma A P)
  boundary : ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {I : Cube S} {φ ψ : Shape I} {P a f s},
    HasType B Γ f (.ext φ ψ P a) → Typed B.cube s I → Holds B (φ.atPoint s) →
    D.TermEq B Γ (.eval f s) (a.ps (.single s)) (P.ps (.single s))
  extBeta : ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {I : Cube S} {φ ψ : Shape I} {P a b s},
    Shape.Inclusion T φ ψ → WFContext B Γ →
    IsType (B.over ψ) (Γ.ps .weaken) P → HasType (B.over φ) (Γ.ps .weaken) a P →
    HasType (B.over ψ) (Γ.ps .weaken) b P → TmEq (B.over φ) (Γ.ps .weaken) b a P →
    Typed B.cube s I → Holds B (ψ.atPoint s) →
    D.TermEq (B.over φ) (Γ.ps .weaken) b a P →
    D.TermEq B Γ (.eval (.extLam ψ b) s) (b.ps (.single s)) (P.ps (.single s))
  extEta : ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {I : Cube S} {φ ψ : Shape I} {P a f},
    HasType B Γ f (.ext φ ψ P a) →
    D.TermEq B Γ f (.extLam ψ (.eval (f.ps .weaken) (.var 0))) (.ext φ ψ P a)

end Coordinates
end RSTT.Descent
