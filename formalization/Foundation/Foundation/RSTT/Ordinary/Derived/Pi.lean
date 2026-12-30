import Foundation.RSTT.Ordinary.Dependent

/-!
# Abstraction and application to the newest variable

The two operations on sections are inverse by judgmental β and η.
The proofs work at an arbitrary dependent codomain.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S} {n m l k : Nat}
  {B : Base T n} {Γ : Ctx S n m} {Θ : Ctx S n l} {Ω : Ctx S n k}
  {σ τ : TSub S n m l} {A : Ty S n m} {P : Ty S n (m+1)}
  {a b : Tm S n m}

def Tm.expand (f : Tm S n m) : Tm S n (m+1) :=
  .app (f.sub TSub.shift) (.var 0)

theorem Tm.reopen (d : Tm S n (m+1)) :
    (d.sub (TSub.lift TSub.shift)).sub (TSub.one (.var 0)) = d := by
  have e : TSub.comp (TSub.lift (TSub.shift : TSub S n m (m+1))) (TSub.one (.var 0)) = Tm.var := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [sub_comp, e, sub_id]

namespace Derivation

variable {f g : Tm S n m} {d : Tm S n (m+1)}

def expand (u : HasType B Γ f (.pi A P)) :
    HasType B (Γ.snoc A) f.expand P :=
  let r := u.regular
  u.etaBody (.snoc r.ctx r.out.openPi.1)

def expandEq (e : TmEq B Γ f g (.pi A P)) :
    TmEq B (Γ.snoc A) f.expand g.expand P := by
  let r := e.regular
  let w := Derivation.snoc r.ctx r.out.1.openPi.1
  have t : TmEq B (Γ.snoc A) (f.sub TSub.shift) (g.sub TSub.shift)
      (.pi (A.sub TSub.shift) (P.sub (TSub.lift TSub.shift))) := e.weaken w
  have u := t.appCongr (.refl (.var w 0))
  rw [Ty.reopen] at u
  exact u

def expandLam (b : HasType B (Γ.snoc A) d P) :
    TmEq B (Γ.snoc A) (Tm.lam d).expand d P := by
  let r := b.regular
  let a := r.ctx.openCtx.2
  let w := Derivation.snoc r.ctx (a.weaken r.ctx)
  let h := (TypedSubst.shift r.ctx).lift (A := A) w (.tyRefl (a.weaken r.ctx))
  have t : HasType B _ (d.sub (TSub.lift TSub.shift)) (P.sub (TSub.lift TSub.shift)) :=
    b.replace h
  have e := Derivation.piBeta (a.weaken r.ctx) t (.var r.ctx 0)
  rw [Ty.reopen, Tm.reopen] at e
  exact e

end Derivation

end RSTT.Ordinary
