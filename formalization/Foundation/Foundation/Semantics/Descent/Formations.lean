import Foundation.Semantics.Descent.Independence

/-!
# Localizing both tree-independence premises of Basic
-/
namespace RSTT.Descent
open Ordinary Semantics Classifying
universe o h t s
variable {S : Signature} {T : Language S} {M : CwF.{o,h,t,s}}
  {n m : Nat} {B : Base T n} {Γ : Ctx S n m} {A C P : Ty S n m}
  {a b c : Tm S n m}

namespace Coordinates
variable {D : Coordinates T M}

structure Formations (D : Coordinates T M) : Prop where
  symbol : ∀ {n m k l i} {B : Base T n} {Γ : Ctx S n m} {ρ : PSub S k n} {σ : TSub S n l m}
    (x y : IsType B Γ (.symbol i ρ σ)), D.EqualFormation x y
  unit : ∀ {n m} {B : Base T n} {Γ : Ctx S n m} (w v : WFContext B Γ),
    D.EqualFormation (.unitF w) (.unitF v)
  path : ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {A a b}
    (p q : IsType B Γ A) (x u : HasType B Γ a A) (y v : HasType B Γ b A),
    D.EqualFormation p q → D.Aligned x u → D.Aligned y v →
    D.EqualFormation (.pathF p x y) (.pathF q u v)
  pi : ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {A P}
    (p q : IsType B Γ A) (x y : IsType B (Γ.snoc A) P),
    D.EqualFormation p q → D.EqualFormation x y → D.EqualFormation (.piF p x) (.piF q y)
  sigma : ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {A P}
    (p q : IsType B Γ A) (x y : IsType B (Γ.snoc A) P),
    D.EqualFormation p q → D.EqualFormation x y → D.EqualFormation (.sigmaF p x) (.sigmaF q y)
  ext : ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {I : Cube S} {φ ψ : Shape I} {P a}
    (u v : Shape.Inclusion T φ ψ) (w z : WFContext B Γ)
    (p q : IsType (B.over ψ) (Γ.ps .weaken) P) (x y : HasType (B.over φ) (Γ.ps .weaken) a P),
    D.EqualFormation p q → D.Aligned x y →
    D.EqualFormation (.extF u w p x) (.extF v z q y)

namespace Heads
variable (H : D.Heads) (K : D.Ambiguity)
include H K

theorem align (x y : HasType B Γ a A) : D.Aligned x y :=
  H.compare K x y (.tyRefl x.regular.out)

theorem tmRaw {X : Context T} {x y : Value X} (e : x.expr = y.expr) (t : x.tp = y.tp) :
    D.val x = D.val y := by
  obtain ⟨a,A,x⟩ := x
  obtain ⟨b,C,y⟩ := y
  change a = b at e
  change A = C at t
  cases e
  cases t
  exact H.toCasts.remove (H.align K x y) X.wf

variable (F : D.Formations)
include F

def FormationBound (D : Coordinates T M) (i : Nat) : Prop :=
  ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {A : Ty S n m} (p q : IsType B Γ A),
    sizeOf p < i → D.EqualFormation p q

theorem formationBound (i : Nat) : FormationBound D i := by
  induction i with
  | zero => intro _ _ _ _ _ _ _ h; omega
  | succ i ih =>
    intro n m B Γ A p q h
    cases p
    case symbolF => exact F.symbol _ _
    case unitF => cases q; exact F.unit _ _
    case pathF p x y =>
      cases q
      simp at h
      exact F.path _ _ _ _ _ _ (ih _ _ (by omega)) (H.align K _ _) (H.align K _ _)
    case piF p x =>
      cases q
      simp at h
      exact F.pi _ _ _ _ (ih _ _ (by omega)) (ih _ _ (by omega))
    case sigmaF p x =>
      cases q
      simp at h
      exact F.sigma _ _ _ _ (ih _ _ (by omega)) (ih _ _ (by omega))
    case extF =>
      cases q
      simp at h
      exact F.ext _ _ _ _ _ _ _ _ (ih _ _ (by omega)) (H.align K _ _)

theorem tyRaw {X : Context T} {x y : Code X} (e : x.expr = y.expr) :
    D.ty x = D.ty y := by
  obtain ⟨A,x⟩ := x
  obtain ⟨C,y⟩ := y
  change A = C at e
  cases e
  exact H.formationBound K F _ x y (Nat.lt_succ_self _) X.wf

end Heads

end Coordinates
end RSTT.Descent
