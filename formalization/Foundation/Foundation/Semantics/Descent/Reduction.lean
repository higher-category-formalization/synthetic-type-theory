import Foundation.Semantics.Descent.Frontier

/-!
# Subject reduction along the exceptional spines

Only the reductions needed to analyze incomparable intermediate types
are included. J is a rigid head and needs no computation step here.
-/
namespace RSTT.Descent
open Ordinary
variable {S : Signature} {T : Language S} {n m : Nat}
  {B : Base T n} {Γ : Ctx S n m} {A C : Ty S n m}

inductive Step (B : Base T n) : Tm S n m → Tm S n m → Prop where
  | pi : Step B (.app (.lam b) a) (b.sub (TSub.one a))
  | fstPair : Step B (.fst (.pair a b)) a
  | sndPair : Step B (.snd (.pair a b)) b
  | ext : Step B (.eval (.extLam ψ b) s) (b.ps (.single s))
  | left : Holds B p → Step B (.glue p q a b) a
  | right : Holds B q → Step B (.glue p q a b) b
  | app : Step B f g → Step B (.app f a) (.app g a)
  | fst : Step B a b → Step B (.fst a) (.fst b)
  | snd : Step B a b → Step B (.snd a) (.snd b)
  | eval : Step B f g → Step B (.eval f s) (.eval g s)

variable {a b : Tm S n m}

def Root (B : Base T n) (Γ : Ctx S n m) : Tm S n m → Ty S n m → Prop
  | .glue p q a b, A =>
    (Holds B p → Nonempty (TmEq B Γ (.glue p q a b) a A)) ∧
    (Holds B q → Nonempty (TmEq B Γ (.glue p q a b) b A))
  | .lam b, .pi A P =>
    ∀ {a}, HasType B Γ a A →
      Nonempty (TmEq B Γ (.app (.lam b) a) (b.sub (TSub.one a)) (P.sub (TSub.one a)))
  | .pair x y, .sigma A P =>
    Nonempty (TmEq B Γ (.fst (.pair x y)) x A) ∧
    Nonempty (TmEq B Γ (.snd (.pair x y)) y (P.sub (TSub.one (.fst (.pair x y)))))
  | .extLam ψ b, @Ty.ext _ _ _ I _ μ P _ => ∀ {s}, Typed B.cube s I → Holds B (μ.atPoint s) →
    Nonempty (TmEq B Γ (.eval (.extLam ψ b) s) (b.ps (.single s)) (P.ps (.single s)))
  | _, _ => True

namespace Root

theorem convert (r : Root B Γ a A) (e : TyEq B Γ A C) : Root B Γ a C := by
  cases a with
  | glue =>
    exact ⟨fun h => (r.1 h).elim fun k => ⟨.eqConv k e⟩,
      fun h => (r.2 h).elim fun k => ⟨.eqConv k e⟩⟩
  | lam =>
    cases invert e with
    | pi u v =>
      intro x t
      let t' := Derivation.conv t (.tySym u)
      obtain ⟨k⟩ := r t'
      exact ⟨.eqConv k (v.replace (.one u.regular.ctx t'))⟩
    | _ => trivial
  | pair =>
    cases invert e with
    | sigma u v =>
      obtain ⟨⟨p⟩,⟨q⟩⟩ := r
      exact ⟨⟨.eqConv p u⟩,⟨.eqConv q (v.replace (.one u.regular.ctx p.regular.out.2.1))⟩⟩
    | _ => trivial
  | extLam =>
    cases invert e with
    | ext _ _ v _ =>
      intro s t h
      obtain ⟨k⟩ := r t h
      exact ⟨.eqConv k (v.atMember t h)⟩
    | _ => trivial
  | _ => trivial

theorem typed {a : Tm S n m} {A : Ty S n m} (d : HasType B Γ a A) : Root B Γ a A :=
  match d with
  | .conv x e => (typed x).convert e
  | .lam p b => fun x => ⟨.piBeta p b x⟩
  | .pair p q x y =>
    let v := Derivation.fstBeta p q x y
    let e := q.fiberEq v
    ⟨⟨v⟩,⟨.eqConv (.sndBeta p q x y e) (.tySym e)⟩⟩
  | .extIntro i w p x y r => fun t h => ⟨.extBeta i w p x y r t h⟩
  | .glue u c x y e => ⟨fun h => ⟨.betaL h u c x y e⟩, fun h => ⟨.betaR h u c x y e⟩⟩
  | .var .. | .unit .. | .idElim .. | .introId .. | .app .. | .fst .. |
    .snd .. | .evalAt .. | .abort .. => True.intro

end Root

/-- Every typing of the same expression admits the same reduct.
The equality is derived in the type of that particular typing. -/
theorem Step.subject (d : Step B a b) (x : HasType B Γ a A) :
    Nonempty (TmEq B Γ a b A) := by
  induction d generalizing A with
  | pi =>
    obtain ⟨_,_,f,u,p⟩ := Rigid.reveal x
    obtain ⟨e⟩ := Root.typed f u
    exact ⟨.eqConv e p⟩
  | fstPair =>
    obtain ⟨_,_,u,p⟩ := Rigid.reveal x
    obtain ⟨e⟩ := (Root.typed u).1
    exact ⟨.eqConv e p⟩
  | sndPair =>
    obtain ⟨_,_,u,p⟩ := Rigid.reveal x
    obtain ⟨e⟩ := (Root.typed u).2
    exact ⟨.eqConv e p⟩
  | ext =>
    obtain ⟨_,_,_,_,_,u,⟨t⟩,h,p⟩ := Rigid.reveal x
    obtain ⟨e⟩ := Root.typed u t h
    exact ⟨.eqConv e p⟩
  | left h => exact (Root.typed x).1 h
  | right h => exact (Root.typed x).2 h
  | app _ ih =>
    obtain ⟨_,_,f,u,p⟩ := Rigid.reveal x
    obtain ⟨e⟩ := ih f
    exact ⟨.eqConv (e.appCongr (.refl u)) p⟩
  | fst _ ih =>
    obtain ⟨_,_,u,p⟩ := Rigid.reveal x
    obtain ⟨e⟩ := ih u
    exact ⟨.eqConv (.fstEq e) p⟩
  | snd _ ih =>
    obtain ⟨_,_,u,p⟩ := Rigid.reveal x
    obtain ⟨e⟩ := ih u
    exact ⟨.eqConv e.sndCongr p⟩
  | eval _ ih =>
    obtain ⟨_,_,_,_,_,u,⟨t⟩,h,p⟩ := Rigid.reveal x
    obtain ⟨e⟩ := ih u
    exact ⟨.eqConv (.evalEq e t h) p⟩

theorem Spine.compute (h : Spine B .compute a) : ∃ b, Step B a b := by
  generalize e : Obstacle.compute = k at h
  induction h <;> cases e
  case pi => exact ⟨_,.pi⟩
  case fstPair => exact ⟨_,.fstPair⟩
  case sndPair => exact ⟨_,.sndPair⟩
  case ext => exact ⟨_,.ext⟩
  case app ih => obtain ⟨_,i⟩ := ih rfl; exact ⟨_,.app i⟩
  case fst ih => obtain ⟨_,i⟩ := ih rfl; exact ⟨_,.fst i⟩
  case snd ih => obtain ⟨_,i⟩ := ih rfl; exact ⟨_,.snd i⟩
  case eval ih => obtain ⟨_,i⟩ := ih rfl; exact ⟨_,.eval i⟩

theorem Spine.split (h : Spine B .split a) :
    ∃ p q, Nonempty (Holds B (.disj p q)) ∧ (∃ b, Step (B.add p) a b) ∧
      (∃ c, Step (B.add q) a c) := by
  generalize e : Obstacle.split = k at h
  induction h <;> cases e
  case glue u =>
    exact ⟨_,_,⟨u⟩,⟨_,.left (bySlot (u.context.cons (leftForm u)) .here)⟩,
      ⟨_,.right (bySlot (u.context.cons (rightForm u)) .here)⟩⟩
  case app ih =>
    obtain ⟨p,q,u,⟨_,i⟩,⟨_,j⟩⟩ := ih rfl
    exact ⟨p,q,u,⟨_,.app i⟩,⟨_,.app j⟩⟩
  case fst ih =>
    obtain ⟨p,q,u,⟨_,i⟩,⟨_,j⟩⟩ := ih rfl
    exact ⟨p,q,u,⟨_,.fst i⟩,⟨_,.fst j⟩⟩
  case snd ih =>
    obtain ⟨p,q,u,⟨_,i⟩,⟨_,j⟩⟩ := ih rfl
    exact ⟨p,q,u,⟨_,.snd i⟩,⟨_,.snd j⟩⟩
  case eval ih =>
    obtain ⟨p,q,u,⟨_,i⟩,⟨_,j⟩⟩ := ih rfl
    exact ⟨p,q,u,⟨_,.eval i⟩,⟨_,.eval j⟩⟩

end RSTT.Descent
