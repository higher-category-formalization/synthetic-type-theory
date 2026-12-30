import Foundation.Semantics.Descent.Inversion

/-!
# A fragment with unique types

Variables and annotated J determine their types. This property is
preserved on the function or subject side of an elimination. Arguments
need no uniqueness hypothesis.
-/
namespace RSTT.Descent
open Ordinary
variable {S : Signature} {T : Language S} {n m : Nat}
  {B : Base T n} {Γ : Ctx S n m} {A C : Ty S n m}


inductive Rigid : Tm S n m → Prop where
  | var (i) : Rigid (.var i)
  | unit : Rigid .unit
  | j (R d) : Rigid (.j R d)
  | app : Rigid f → Rigid (.app f a)
  | fst : Rigid a → Rigid (.fst a)
  | snd : Rigid a → Rigid (.snd a)
  | eval : Rigid f → Rigid (.eval f s)

namespace Rigid
variable {a : Tm S n m}

def Reveal (B : Base T n) (Γ : Ctx S n m) (C : Ty S n m) : Tm S n m → Type
  | .var i => TyEq B Γ (Γ.lookup i) C
  | .unit => TyEq B Γ .unit C
  | .j R _ => TyEq B Γ R C
  | .app f a => Σ (A : Ty S n m) (P : Ty S n (m+1)),
    HasType B Γ f (.pi A P) × HasType B Γ a A × TyEq B Γ (P.sub (TSub.one a)) C
  | .fst a => Σ (A : Ty S n m) (P : Ty S n (m+1)),
    HasType B Γ a (.sigma A P) × TyEq B Γ A C
  | .snd a => Σ (A : Ty S n m) (P : Ty S n (m+1)),
    HasType B Γ a (.sigma A P) × TyEq B Γ (P.sub (TSub.one (.fst a))) C
  | .eval f s => Σ (I : Cube S) (φ ψ : Shape I) (P : Ty S (n+1) m) (x : Tm S (n+1) m),
    HasType B Γ f (.ext φ ψ P x) × PLift (Typed B.cube s I) ×
    Holds B (ψ.atPoint s) × TyEq B Γ (P.ps (.single s)) C
  | _ => Unit

def post (e : TyEq B Γ A C) (x : Reveal B Γ A a) : Reveal B Γ C a :=
  by
    cases a with
    | var | unit | j => exact .tyTrans x e
    | app =>
      obtain ⟨A,P,u,v,p⟩ := x
      exact ⟨A,P,u,v,.tyTrans p e⟩
    | fst | snd =>
      obtain ⟨A,P,u,p⟩ := x
      exact ⟨A,P,u,.tyTrans p e⟩
    | eval =>
      obtain ⟨I,φ,ψ,P,b,u,t,h,p⟩ := x
      exact ⟨I,φ,ψ,P,b,u,t,h,.tyTrans p e⟩
    | _ => exact ()

def reveal {a : Tm S n m} {A : Ty S n m} (x : HasType B Γ a A) : Reveal B Γ A a :=
  match x with
  | .conv x e => post e (reveal x)
  | .var w i => .tyRefl (w.lookup i)
  | .unit w => .tyRefl (.unitF w)
  | .idElim r _ _ => .tyRefl r
  | .app u v => ⟨_,_,u,v,.tyRefl (Derivation.app u v).regular.out⟩
  | .fst u => ⟨_,_,u,.tyRefl (Derivation.fst u).regular.out⟩
  | .snd u => ⟨_,_,u,.tyRefl (Derivation.snd u).regular.out⟩
  | .evalAt u t h r => ⟨_,_,_,_,_,u,⟨t⟩,h,.tyRefl r⟩
  | .abort .. | .glue .. | .lam .. | .pair .. | .introId .. | .extIntro .. => ()

theorem unique (r : Rigid a) (x : HasType B Γ a A) (y : HasType B Γ a C) :
    Nonempty (TyEq B Γ A C) := by
  induction r generalizing A C with
  | var | unit | j => exact ⟨.tyTrans (.tySym (reveal x)) (reveal y)⟩
  | app _ ih =>
    obtain ⟨_,_,u,z,p⟩ := reveal x
    obtain ⟨_,_,v,_,q⟩ := reveal y
    obtain ⟨e⟩ := ih u v
    let t := (piParameters e).2.replace (.one z.regular.ctx z)
    exact ⟨.tyTrans (.tySym p) (.tyTrans t q)⟩
  | fst _ ih =>
    obtain ⟨_,_,u,p⟩ := reveal x
    obtain ⟨_,_,v,q⟩ := reveal y
    obtain ⟨e⟩ := ih u v
    exact ⟨.tyTrans (.tySym p) (.tyTrans (sigmaParameters e).1 q)⟩
  | snd _ ih =>
    obtain ⟨_,_,u,p⟩ := reveal x
    obtain ⟨_,_,v,q⟩ := reveal y
    obtain ⟨e⟩ := ih u v
    let t := (sigmaParameters e).2.replace (.one u.regular.ctx (.fst u))
    exact ⟨.tyTrans (.tySym p) (.tyTrans t q)⟩
  | eval _ ih =>
    obtain ⟨_,_,_,_,_,u,⟨t⟩,h,p⟩ := reveal x
    obtain ⟨_,_,_,_,_,v,_,_,q⟩ := reveal y
    obtain ⟨e⟩ := ih u v
    cases invert e with
    | ext _ _ j _ => exact ⟨.tyTrans (.tySym p) (.tyTrans (j.atMember t h) q)⟩

end Rigid
end RSTT.Descent
