import Foundation.Semantics.Descent.Alignment
import Foundation.Semantics.Descent.Termination

/-!
# A local criterion for independence of the typing tree

The matching-head comparison is shared by the two inductions.
With an explicit ambiguity law it suffices to decrease typing trees.
With only computation and cover descent, first decrease the closed
comparison order. Within one expression strip conversions by size.
-/
namespace RSTT.Descent
open Ordinary Semantics Classifying Access
universe o h t s
variable {S : Signature} {T : Language S} {M : CwF.{o,h,t,s}}
  {n m : Nat} {B : Base T n} {Γ : Ctx S n m} {A C P : Ty S n m}
  {a b c : Tm S n m}

namespace Coordinates
variable {D : Coordinates T M}

def RelatedTypes {a b : Tm S n m} (_x : HasType B Γ a A) (_y : HasType B Γ b C) :=
  Nonempty (TyEq B Γ A C)

def AtTerm (D : Coordinates T M) (B : Base T n) (Γ : Ctx S n m) (a : Tm S n m) : Prop :=
  ∀ {A} (x y : HasType B Γ a A) (w : WFContext B Γ),
    D.val (sectionAt w x) = D.val (sectionAt w y)

def Computes (D : Coordinates T M) : Prop :=
  ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {a b A}, Step B a b →
    ∀ (x : HasType B Γ a A) (w : WFContext B Γ),
    ∃ y : HasType B Γ b A, D.val (sectionAt w x) = D.val (sectionAt w y)

theorem Computes.back (L : D.Computes) (s : Step B a b) (h : D.AtTerm B Γ b) :
    D.AtTerm B Γ a := by
  intro A x y w
  obtain ⟨u,p⟩ := L s x w
  obtain ⟨v,q⟩ := L s y w
  exact p.trans ((h u v w).trans q.symm)

structure Local (D : Coordinates T M) : Prop where
  computes : D.Computes
  void : ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {a}, Holds B .bot → D.AtTerm B Γ a
  cover : ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {a p q},
    Holds B (.disj p q) → D.AtTerm (B.add p) Γ a → D.AtTerm (B.add q) Γ a → D.AtTerm B Γ a

def Below (D : Coordinates T M) (z : Closed S) :=
  ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {a : Tm S n m} {A C : Ty S n m}
    (x : HasType B Γ a A) (y : HasType B Γ a C),
    TyEq B Γ A C → Down (close a) z → D.Aligned x y

namespace Local
variable (L : D.Local) (H : D.Heads)
include L H

theorem blocked (ih : D.Below (close a)) {k} (s : Spine B k a)
    (x : HasType B Γ a A) (y : HasType B Γ a C) : D.Aligned x y := by
  have back {U : Base T n} {b} (r : Step U a b) : D.AtTerm U Γ a := by
    apply Computes.back L.computes r
    intro _ i j w
    exact H.toCasts.remove (ih i j (.tyRefl i.regular.out) (.inr (jump r))) w
  suffices h : D.AtTerm B Γ a from fun _ _ _ _ => h _ _ _
  cases k with
  | compute => obtain ⟨_,r⟩ := s.compute; exact back r
  | split =>
    obtain ⟨_,_,⟨u⟩,⟨_,p⟩,⟨_,q⟩⟩ := s.split
    exact L.cover u (back p) (back q)
  | empty => obtain ⟨h⟩ := s.empty; exact L.void h

end Local

namespace Heads
variable (H : D.Heads)
include H

set_option maxHeartbeats 2000000 in
theorem compareNode {i}
    (policy : D.Ambiguity ∨ D.Local ∧ D.Below (close a))
    (ih : ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {b : Tm S n m} {A C : Ty S n m}
      (x : HasType B Γ b A) (y : HasType B Γ b C), TyEq B Γ A C → Down (close b) (close a) →
      sizeOf x < i → D.Aligned x y)
    (ihSame : ∀ {A C} (x : HasType B Γ a A), sizeOf x < i →
      ∀ y : HasType B Γ a C, TyEq B Γ A C → D.Aligned x y)
    (x : HasType B Γ a A) (hx : sizeOf x < i+1)
    (j : Nat) (rhs : HasType B Γ a C) (e : TyEq B Γ A C) (hy : sizeOf rhs < j) :
    D.Aligned x rhs := by
  induction j generalizing C with
  | zero => omega
  | succ j ih' =>
  cases x
  case conv z p => exact H.toCasts.left p (ihSame z (by simp at hx; omega) rhs (.tyTrans p e))
  case idElim U a P d u x b =>
    suffices r : ∀ {j' : Tm S n m} (z : HasType B Γ j' C), Tm.j (Ty.jType U a P) d = j' →
        sizeOf z < j+1 → D.Aligned (.idElim u x b) z from r rhs rfl hy
    intro j' z hp hz
    cases z
    case conv z p =>
      subst j'
      exact H.toCasts.right p (ih' z (.tyTrans e (.tySym p)) (by simp at hz; omega))
    case idElim u' x' b' =>
      simp only [Tm.j.injEq, Ty.jType, Ty.pi.injEq, Ty.path.injEq] at hp
      rcases hp with ⟨⟨rfl, ⟨_, h, _⟩, rfl⟩, rfl⟩
      have r := congrArg (fun t => Tm.sub (TSub.one .unit) t) h
      rw [cancelTm, cancelTm] at r
      cases r
      exact H.j u x b u' x' b' (ih x x' (.tyRefl x.regular.out) (.inl (centerChild P)) (by simp at hx; omega))
        (ih b b' (.tyRefl b.regular.out) (.inl .baseJ) (by simp at hx; omega))
    all_goals cases hp
  case' var =>
    cases rhs
    case var =>
      exact H.var _ _ _
  case' unit =>
    cases rhs
    case unit =>
      exact H.unit _ _
  case' introId x =>
    cases rhs
    case introId y =>
      cases invert e with
      | path t _ _ => exact H.refl x y t (ih x y t (.inl .refl) (by simp at hx; omega))
  case' lam d x =>
    cases rhs
    case lam f y =>
      let p := piParameters e
      exact H.lam d x f y p.1 p.2 (ih x _ p.2 (.inl (lamChild _)) (by simp at hx; omega))
  case' pair d p x y =>
    cases rhs
    case pair f q u v =>
      let t := sigmaParameters e
      exact H.pair d p x y f q u v t.1 t.2 (ih x u t.1 (.inl .pairL) (by simp at hx; omega))
        (ih y v (t.2.replace (.one x.regular.ctx x)) (.inl .pairR) (by simp at hx; omega))
  case' abort =>
    cases rhs
    case abort =>
      exact H.abort _ _ _ _ e
  case' glue u d x y t =>
    cases rhs
    case glue v f r s k =>
      exact H.glue u d x y t v f r s k e
        (ih x r (e.addHyp e.regular.ctx (leftForm u)) (.inr .left) (by simp at hx; omega))
        (ih y s (e.addHyp e.regular.ctx (rightForm u)) (.inr .right) (by simp at hx; omega))
  case' extIntro w p x y t =>
    cases rhs
    case extIntro k =>
      cases invert e with
      | ext _ _ j _ => exact H.ext _ w p x y t _ _ _ _ k _ j (ih y k j (.inl (pointChild _ _)) (by simp at hx; omega))
  case' app u x =>
    cases rhs
    case app v y =>
      by_cases h : RelatedTypes u v
      · obtain ⟨t⟩ := h
        exact H.app u x v y e t (ih u v t (.inl .appL) (by simp at hx; omega)) (ih x y (piParameters t).1 (.inl .appR) (by simp at hx; omega))
      · rcases policy with K|⟨L,next⟩
        · exact K.app u x v y e h
        obtain ⟨_,s⟩ := Status.app u v h _
        exact L.blocked H next s _ _
  case' fst u =>
    cases rhs
    case fst v =>
      by_cases h : RelatedTypes u v
      · obtain ⟨t⟩ := h
        exact H.fst u v e t (ih u v t (.inl .fst) (by simp at hx; omega))
      · rcases policy with K|⟨L,next⟩
        · exact K.fst u v e h
        obtain ⟨_,s,_⟩ := Status.projections u v h
        exact L.blocked H next s _ _
  case' snd u =>
    cases rhs
    case snd v =>
      by_cases h : RelatedTypes u v
      · obtain ⟨t⟩ := h
        exact H.snd u v e t (ih u v t (.inl .snd) (by simp at hx; omega))
      · rcases policy with K|⟨L,next⟩
        · exact K.snd u v e h
        obtain ⟨_,_,s⟩ := Status.projections u v h
        exact L.blocked H next s _ _
  case' evalAt t h u r =>
    cases rhs
    case evalAt v t' h' r' =>
      by_cases k : RelatedTypes u v
      · obtain ⟨i⟩ := k
        exact H.eval u t h r v t' h' r' e i (ih u v i (.inl .eval) (by simp at hx; omega))
      · rcases policy with K|⟨L,next⟩
        · exact K.eval u t h r v t' h' r' e k
        obtain ⟨_,s⟩ := Status.evaluation u v k _
        exact L.blocked H next s _ _
  all_goals
    rename_i z p
    exact H.toCasts.right p (ih' z (.tyTrans e (.tySym p)) (by simp at hy; omega))


variable (K : D.Ambiguity)
include K

def Bounded (D : Coordinates T M) (i : Nat) : Prop :=
  ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {a : Tm S n m} {A C : Ty S n m}
    (x : HasType B Γ a A) (y : HasType B Γ a C), TyEq B Γ A C → sizeOf x < i → D.Aligned x y

theorem step {i} (ih : Bounded D i) {n m} {B : Base T n} {Γ : Ctx S n m}
    {a : Tm S n m} {A : Ty S n m} (x : HasType B Γ a A) (hx : sizeOf x < i+1)
    (j : Nat) {C : Ty S n m} (rhs : HasType B Γ a C) (hy : sizeOf rhs < j)
    (e : TyEq B Γ A C) : D.Aligned x rhs := by
  exact H.compareNode (.inl K) (fun x y e _ h => ih x y e h)
    (fun x h y e => ih x y e h) x hx j rhs e hy

theorem bounded (i : Nat) : Bounded D i := by
  induction i with
  | zero => intro _ _ _ _ _ _ _ _ _ _ h; omega
  | succ i ih =>
    intro _ _ _ _ _ _ _ x y e hx
    exact H.step K ih x hx _ y (Nat.lt_succ_self _) e

theorem compare (x : HasType B Γ a A) (y : HasType B Γ a C)
    (e : TyEq B Γ A C) : D.Aligned x y :=
  H.bounded K _ x y e (Nat.lt_succ_self _)

end Heads

namespace Local
variable (L : D.Local) (H : D.Heads)
include L H

theorem node (ih : D.Below (close a)) (i : Nat) (x : HasType B Γ a A) (hx : sizeOf x < i)
    (rhs : HasType B Γ a C) (e : TyEq B Γ A C) : D.Aligned x rhs := by
  induction i generalizing A C with
  | zero => omega
  | succ i ihSame =>
    exact H.compareNode (.inr ⟨L,ih⟩) (fun x y e r _ => ih x y e r) ihSame
      x hx _ rhs e (Nat.lt_succ_self _)

theorem compare (x : HasType B Γ a A) (y : HasType B Γ a C)
    (e : TyEq B Γ A C) : D.Aligned x y := by
  have all (z : Closed S) (h : Safe z) :
      ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {a : Tm S n m} {A C : Ty S n m}
        (x : HasType B Γ a A) (y : HasType B Γ a C), TyEq B Γ A C → close a = z → D.Aligned x y := by
    induction h with
    | intro z _ ih =>
      intro _ _ _ _ _ _ _ u v p hz
      subst z
      exact L.node H (fun i j k r => ih _ r i j k rfl) _ u (Nat.lt_succ_self _) v p
  exact all _ (termination x) x y e rfl

end Local
end Coordinates
end RSTT.Descent
