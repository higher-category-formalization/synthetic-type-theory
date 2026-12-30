import Foundation.Semantics.Descent.Congruence
import Foundation.Semantics.Descent.Inversion

/-!
# Comparing two typing trees of the same expression

Compare observations only after conversion to a common target.
The native observations at inequivalent types can stay distinct.
-/
namespace RSTT.Descent
open Ordinary Semantics Classifying
universe o h t s
variable {S : Signature} {T : Language S} {M : CwF.{o,h,t,s}}
  {n m : Nat} {B : Base T n} {Γ : Ctx S n m} {A C P : Ty S n m}
  {a b c : Tm S n m}

namespace Coordinates
variable {D : Coordinates T M}

def Aligned (D : Coordinates T M) (x : HasType B Γ a A) (y : HasType B Γ b C) : Prop :=
  ∀ (R : Ty S n m) (p : TyEq B Γ A R) (q : TyEq B Γ C R) (w : WFContext B Γ),
    D.val (sectionAt w (.conv x p)) = D.val (sectionAt w (.conv y q))

def EqualFormation (D : Coordinates T M) (x y : IsType B Γ A) : Prop :=
  ∀ w : WFContext B Γ, D.ty (family w x) = D.ty (family w y)

structure Casts (D : Coordinates T M) : Prop where
  identity : ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {a A}
    (x : HasType B Γ a A) (w : WFContext B Γ),
    D.val (sectionAt w (.conv x (.tyRefl x.regular.out))) = D.val (sectionAt w x)
  compose : ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {a A C E}
    (x : HasType B Γ a A) (p : TyEq B Γ A C) (q : TyEq B Γ C E) (w : WFContext B Γ),
    D.val (sectionAt w (.conv (.conv x p) q)) = D.val (sectionAt w (.conv x (.tyTrans p q)))

namespace Casts
variable (L : D.Casts) {E : Ty S n m}
include L

theorem left {x : HasType B Γ a A} {y : HasType B Γ b C} (p : TyEq B Γ A E)
    (h : D.Aligned x y) : D.Aligned (.conv x p) y :=
  fun _ q r w => (L.compose x p q w).trans (h _ _ r w)

theorem right {x : HasType B Γ a A} {y : HasType B Γ b C} (p : TyEq B Γ C E)
    (h : D.Aligned x y) : D.Aligned x (.conv y p) :=
  fun _ q r w => (h _ q (.tyTrans p r) w).trans (L.compose y p r w).symm

theorem remove {x : HasType B Γ a A} {y : HasType B Γ b A} (h : D.Aligned x y)
    (w : WFContext B Γ) : D.val (sectionAt w x) = D.val (sectionAt w y) :=
  (L.identity x w).symm.trans ((h _ _ _ w).trans (L.identity y w))

end Casts

/-- Four eliminations can hide genuinely incomparable intermediate types.
The premise in each case includes a proof of that incomparability. -/
structure Ambiguity (D : Coordinates T M) : Prop where
  app : ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {A C P Q f a}
    (u : HasType B Γ f (.pi A P)) (x : HasType B Γ a A)
    (v : HasType B Γ f (.pi C Q)) (y : HasType B Γ a C),
    TyEq B Γ (P.sub (TSub.one a)) (Q.sub (TSub.one a)) →
    (¬ Nonempty (TyEq B Γ (.pi A P) (.pi C Q))) →
    D.Aligned (.app u x) (.app v y)
  fst : ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {A C P Q a}
    (u : HasType B Γ a (.sigma A P)) (v : HasType B Γ a (.sigma C Q)),
    TyEq B Γ A C → (¬ Nonempty (TyEq B Γ (.sigma A P) (.sigma C Q))) →
    D.Aligned (.fst u) (.fst v)
  snd : ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {A C P Q a}
    (u : HasType B Γ a (.sigma A P)) (v : HasType B Γ a (.sigma C Q)),
    TyEq B Γ (P.sub (TSub.one (.fst a))) (Q.sub (TSub.one (.fst a))) →
    (¬ Nonempty (TyEq B Γ (.sigma A P) (.sigma C Q))) →
    D.Aligned (.snd u) (.snd v)
  eval : ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {I J : Cube S} {φ ψ : Shape I} {μ ν : Shape J}
    {P Q a b f s} (u : HasType B Γ f (.ext φ ψ P a)) (t : Typed B.cube s I)
    (h : Holds B (ψ.atPoint s)) (r : IsType B Γ (P.ps (.single s)))
    (v : HasType B Γ f (.ext μ ν Q b)) (t' : Typed B.cube s J)
    (h' : Holds B (ν.atPoint s)) (r' : IsType B Γ (Q.ps (.single s))),
    TyEq B Γ (P.ps (.single s)) (Q.ps (.single s)) →
    (¬ Nonempty (TyEq B Γ (.ext φ ψ P a) (.ext μ ν Q b))) →
    D.Aligned (.evalAt u t h r) (.evalAt v t' h' r')

/-- On matching spines the comparison of outputs only requires an
alignment of the immediate term inputs. -/
structure Heads (D : Coordinates T M) : Prop extends D.Casts where
  var : ∀ {n m} {B : Base T n} {Γ : Ctx S n m} (w v : WFContext B Γ) (i : Fin m),
    D.Aligned (.var w i) (.var v i)
  unit : ∀ {n m} {B : Base T n} {Γ : Ctx S n m} (w v : WFContext B Γ),
    D.Aligned (.unit w) (.unit v)
  refl : ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {A C a}
    (x : HasType B Γ a A) (y : HasType B Γ a C),
    TyEq B Γ A C → D.Aligned x y → D.Aligned (.introId x) (.introId y)
  lam : ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {A C P Q b}
    (d : IsType B Γ A) (x : HasType B (Γ.snoc A) b P)
    (e : IsType B Γ C) (y : HasType B (Γ.snoc C) b Q)
    (t : TyEq B Γ A C), TyEq B (Γ.snoc A) P Q →
    D.Aligned x (y.changeCtx (sameCtx t).fit) → D.Aligned (.lam d x) (.lam e y)
  pair : ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {A C P Q a b}
    (d : IsType B Γ A) (p : IsType B (Γ.snoc A) P)
    (x : HasType B Γ a A) (y : HasType B Γ b (P.sub (TSub.one a)))
    (e : IsType B Γ C) (q : IsType B (Γ.snoc C) Q)
    (x' : HasType B Γ a C) (y' : HasType B Γ b (Q.sub (TSub.one a))),
    TyEq B Γ A C → TyEq B (Γ.snoc A) P Q →
    D.Aligned x x' → D.Aligned y y' → D.Aligned (.pair d p x y) (.pair e q x' y')
  j : ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {A a P d}
    (u : IsType B Γ (Ty.jType A a P)) (x : HasType B Γ a A)
    (b : HasType B Γ d (Ty.atPath P a (.refl a)))
    (u' : IsType B Γ (Ty.jType A a P)) (x' : HasType B Γ a A)
    (b' : HasType B Γ d (Ty.atPath P a (.refl a))),
    D.Aligned x x' → D.Aligned b b' → D.Aligned (.idElim u x b) (.idElim u' x' b')
  abort : ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {A C}
    (u v : Holds B .bot) (t : IsType B Γ A) (r : IsType B Γ C),
    TyEq B Γ A C → D.Aligned (.abort u t) (.abort v r)
  glue : ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {A C a b p q}
    (u : Holds B (.disj p q)) (d : IsType B Γ A)
    (x : HasType (B.add p) Γ a A) (y : HasType (B.add q) Γ b A)
    (t : TmEq (B.add (.conj p q)) Γ a b A)
    (v : Holds B (.disj p q)) (e : IsType B Γ C)
    (x' : HasType (B.add p) Γ a C) (y' : HasType (B.add q) Γ b C)
    (r : TmEq (B.add (.conj p q)) Γ a b C),
    TyEq B Γ A C → D.Aligned x x' → D.Aligned y y' →
    D.Aligned (.glue u d x y t) (.glue v e x' y' r)
  ext : ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {I : Cube S} {φ ψ : Shape I} {P Q a b c}
    (u : Shape.Inclusion T φ ψ) (w : WFContext B Γ)
    (p : IsType (B.over ψ) (Γ.ps .weaken) P) (x : HasType (B.over φ) (Γ.ps .weaken) a P)
    (y : HasType (B.over ψ) (Γ.ps .weaken) b P) (t : TmEq (B.over φ) (Γ.ps .weaken) b a P)
    (v : Shape.Inclusion T φ ψ) (w' : WFContext B Γ)
    (q : IsType (B.over ψ) (Γ.ps .weaken) Q) (x' : HasType (B.over φ) (Γ.ps .weaken) c Q)
    (y' : HasType (B.over ψ) (Γ.ps .weaken) b Q) (t' : TmEq (B.over φ) (Γ.ps .weaken) b c Q),
    TyEq (B.over ψ) (Γ.ps .weaken) P Q → D.Aligned y y' →
    D.Aligned (.extIntro u w p x y t) (.extIntro v w' q x' y' t')
  app : ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {A C P Q f a}
    (u : HasType B Γ f (.pi A P)) (x : HasType B Γ a A)
    (v : HasType B Γ f (.pi C Q)) (y : HasType B Γ a C),
    TyEq B Γ (P.sub (TSub.one a)) (Q.sub (TSub.one a)) →
    TyEq B Γ (.pi A P) (.pi C Q) → D.Aligned u v → D.Aligned x y →
    D.Aligned (.app u x) (.app v y)
  fst : ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {A C P Q a}
    (u : HasType B Γ a (.sigma A P)) (v : HasType B Γ a (.sigma C Q)),
    TyEq B Γ A C → TyEq B Γ (.sigma A P) (.sigma C Q) → D.Aligned u v →
    D.Aligned (.fst u) (.fst v)
  snd : ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {A C P Q a}
    (u : HasType B Γ a (.sigma A P)) (v : HasType B Γ a (.sigma C Q)),
    TyEq B Γ (P.sub (TSub.one (.fst a))) (Q.sub (TSub.one (.fst a))) →
    TyEq B Γ (.sigma A P) (.sigma C Q) → D.Aligned u v →
    D.Aligned (.snd u) (.snd v)
  eval : ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {I J : Cube S} {φ ψ : Shape I} {μ ν : Shape J}
    {P Q a b f s} (u : HasType B Γ f (.ext φ ψ P a)) (t : Typed B.cube s I)
    (h : Holds B (ψ.atPoint s)) (r : IsType B Γ (P.ps (.single s)))
    (v : HasType B Γ f (.ext μ ν Q b)) (t' : Typed B.cube s J)
    (h' : Holds B (ν.atPoint s)) (r' : IsType B Γ (Q.ps (.single s))),
    TyEq B Γ (P.ps (.single s)) (Q.ps (.single s)) →
    TyEq B Γ (.ext φ ψ P a) (.ext μ ν Q b) → D.Aligned u v →
    D.Aligned (.evalAt u t h r) (.evalAt v t' h' r')

end Coordinates
end RSTT.Descent
