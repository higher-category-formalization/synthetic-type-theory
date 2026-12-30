import Foundation.Semantics.Classifying.Arrows

/-!
# Inverting type equalities in the full ordinary calculus

The output retains actual derivations of equality of the parameters.
For Π and Σ the comparison of bodies is made in the left telescope.
The extension rule carries two different face contexts.
-/
namespace RSTT.Descent
open Ordinary
variable {S : Signature} {T : Language S} {n m : Nat}
  {B : Base T n} {Γ : Ctx S n m}

inductive Parts (B : Base T n) (Γ : Ctx S n m) : Ty S n m → Ty S n m → Type
  | symbol {k l i} {ρ η : PSub S k n} {σ τ : TSub S n l m} :
      TyEq B Γ (.symbol i ρ σ) (.symbol i η τ) → Parts B Γ (.symbol i ρ σ) (.symbol i η τ)
  | unit : WFContext B Γ → Parts B Γ .unit .unit
  | path : TyEq B Γ A D → TmEq B Γ a a' A → TmEq B Γ b b' A →
      Parts B Γ (.path A a b) (.path D a' b')
  | pi : TyEq B Γ A D → TyEq B (Γ.snoc A) P Q → Parts B Γ (.pi A P) (.pi D Q)
  | sigma : TyEq B Γ A D → TyEq B (Γ.snoc A) P Q → Parts B Γ (.sigma A P) (.sigma D Q)
  | ext {I : Cube S} {φ ψ : Shape I} {X Y : Ty S (n+1) m} {x y : Tm S (n+1) m} :
      Shape.Inclusion T φ ψ → WFContext B Γ →
      TyEq (B.over ψ) (Γ.ps .weaken) X Y → TmEq (B.over φ) (Γ.ps .weaken) x y X →
      Parts B Γ (.ext φ ψ X x) (.ext φ ψ Y y)

variable {A D E : Ty S n m} {P Q : Ty S n (m+1)} {a b : Tm S n m}

def sameCtx (e : TyEq B Γ A D) : CtxEq B (Γ.snoc A) (Γ.snoc D) :=
  .snoc (.refl e.regular.ctx) e.regular.out.1 e.regular.out.2 e

namespace Parts

def ofType (d : IsType B Γ A) : Parts B Γ A A :=
  match d with
  | .symbolF a w p v => .symbol (.tyRefl (.symbolF a w p v))
  | .unitF w => .unit w
  | .pathF u x y => .path (.tyRefl u) (.refl x) (.refl y)
  | .piF u v => .pi (.tyRefl u) (.tyRefl v)
  | .sigmaF u v => .sigma (.tyRefl u) (.tyRefl v)
  | .extF i w u v => .ext i w (.tyRefl u) (.refl v)

def symm (d : Parts B Γ A D) : Parts B Γ D A := by
  cases d with
  | symbol e => exact .symbol (.tySym e)
  | unit w => exact .unit w
  | path e x y => exact .path (.tySym e) (.eqConv (.sym x) e) (.eqConv (.sym y) e)
  | pi e f => exact .pi (.tySym e) ((Derivation.tySym f).changeCtx (sameCtx e).symm.fit)
  | sigma e f => exact .sigma (.tySym e) ((Derivation.tySym f).changeCtx (sameCtx e).symm.fit)
  | ext i w e x => exact .ext i w (.tySym e) (.eqConv (.sym x) (e.restrict w.wf i))

def trans (d : Parts B Γ A D) (h : Parts B Γ D E) : Parts B Γ A E := by
  cases d with
  | symbol e => cases h with | symbol f => exact .symbol (.tyTrans e f)
  | unit w => exact h
  | path e x y =>
    cases h with
    | path f z t => exact .path (.tyTrans e f) (.trans x (.eqConv z (.tySym e))) (.trans y (.eqConv t (.tySym e)))
  | pi e p =>
    cases h with
    | pi f q => exact .pi (.tyTrans e f) (.tyTrans p (q.changeCtx (sameCtx e).fit))
  | sigma e p =>
    cases h with
    | sigma f q => exact .sigma (.tyTrans e f) (.tyTrans p (q.changeCtx (sameCtx e).fit))
  | ext i w e x =>
    cases h with
    | ext _ _ f y => exact .ext i w (.tyTrans e f) (.trans x (.eqConv y (.tySym (e.restrict w.wf i))))

end Parts

/-- No type-constructor injectivity axiom is required. -/
def invert {A D : Ty S n m} (e : TyEq B Γ A D) : Parts B Γ A D :=
  match e with
  | .tyRefl d => Parts.ofType d
  | .tySym e => (invert e).symm
  | .tyTrans e f => (invert e).trans (invert f)
  | .symbolEq a l r e v => .symbol (.symbolEq a l r e v)
  | .pathEq e x y => .path e x y
  | .piEq _ e f => .pi e f
  | .sigmaEq _ e f => .sigma e f
  | .extEq i w e x => .ext i w e x

def piParameters (e : TyEq B Γ (.pi A P) (.pi D Q)) :
    TyEq B Γ A D × TyEq B (Γ.snoc A) P Q :=
  match invert e with
  | .pi d c => (d,c)

def sigmaParameters (e : TyEq B Γ (.sigma A P) (.sigma D Q)) :
    TyEq B Γ A D × TyEq B (Γ.snoc A) P Q :=
  match invert e with
  | .sigma d c => (d,c)

/-- The crucial input for comparing eliminators with the same raw motive
up to conversion. The conclusion is open under both binders of based J. -/
def motive {C C' : Ty S n (m+2)}
    (e : TyEq B Γ (Ty.jType A a C) (Ty.jType D b C')) :
    TyEq B ((Γ.snoc A).snoc (.path (A.sub TSub.shift) (a.sub TSub.shift) (.var 0))) C C' :=
  (piParameters (piParameters e).2).2

end RSTT.Descent
