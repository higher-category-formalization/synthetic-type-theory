import Foundation.RSTT.Ordinary.Derived.Pi
import Foundation.RSTT.Ordinary.Derived.Sigma

/-!
# Dependent currying

For a motive C over z : Σ x : A, P(x), compare Π z, C(z) with
Π x, Π y, C(x,y). The two composites are judgmentally the identity,
including on open terms. Neither function extensionality nor an
identity eliminator is used.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S} {n m l k : Nat}
  {B : Base T n} {Γ : Ctx S n m} {Θ : Ctx S n l} {Ω : Ctx S n k}
  {σ τ : TSub S n m l} {A : Ty S n m} {P : Ty S n (m+1)}
  {a b : Tm S n m}

variable {C : Ty S n (m+1)} {f g : Tm S n m}

def Ty.curried (A : Ty S n m) (P C : Ty S n (m+1)) : Ty S n m :=
  .pi A (.pi P (C.sub TSub.pack))

def Tm.curry (f : Tm S n m) : Tm S n m :=
  .lam (.lam (f.expand.sub TSub.pack))

def Tm.uncurry (g : Tm S n m) : Tm S n m :=
  .lam (g.expand.expand.sub TSub.split)

namespace Derivation

def curried (c : IsType B (Γ.snoc (.sigma A P)) C) : IsType B Γ (A.curried P C) :=
  let s := c.regular.ctx.openCtx.2
  .piF s.openSigma.1 (.piF s.openSigma.2 (c.replace s.packSub))

def curry (u : HasType B Γ f (.pi (.sigma A P) C)) :
    HasType B Γ f.curry (A.curried P C) :=
  let s := u.regular.out.openPi.1
  .lam s.openSigma.1 (.lam s.openSigma.2 (u.expand.replace s.packSub))

def uncurry (c : IsType B (Γ.snoc (.sigma A P)) C) (v : HasType B Γ g (A.curried P C)) :
    HasType B Γ g.uncurry (.pi (.sigma A P) C) :=
  .lam c.regular.ctx.openCtx.2 (c.splitBody v.expand.expand)

def uncurryCurry (u : HasType B Γ f (.pi (.sigma A P) C)) :
    TmEq B Γ f.curry.uncurry f (.pi (.sigma A P) C) := by
  let s := u.regular.out.openPi.1
  let c := u.regular.out.openPi.2
  let b : HasType B ((Γ.snoc A).snoc P) (f.expand.sub TSub.pack) (C.sub TSub.pack) :=
    u.expand.replace s.packSub
  -- Contract both lambdas before splitting the generic pair.
  have e := ((Derivation.lam s.openSigma.2 b).expandLam.expandEq).trans b.expandLam
  have t := (e.replaceEq s.splitSub).eqConv (.tySym c.pairMotive)
  have k := u.expand.termCongr s.pairRoundTrip
  rw [Tm.sub_id, Ty.sub_id, ← Tm.sub_comp] at k
  exact .trans (.lamEq s (.trans t (.sym k))) (.sym (.piEta u))

def curryUncurry (c : IsType B (Γ.snoc (.sigma A P)) C) (v : HasType B Γ g (A.curried P C)) :
    TmEq B Γ g.uncurry.curry g (A.curried P C) := by
  let s := c.regular.ctx.openCtx.2
  let b := v.expand.expand
  -- Contract the single lambda, then compute the two projections.
  have e := (c.splitBody b).expandLam.replaceEq s.packSub
  have t := e.trans (c.splitBodyBeta b)
  have k := (Derivation.lamEq s.openSigma.2 t).trans (.sym (.piEta v.expand))
  exact .trans (.lamEq s.openSigma.1 k) (.sym (.piEta v))

end Derivation

end RSTT.Ordinary
