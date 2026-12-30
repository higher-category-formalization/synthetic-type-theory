import Foundation.RSTT.Ordinary
import Foundation.RSTT.Ordinary.Derived.ExchangeMaps

/-!
# From substitution equations to internal inverse maps

Check the equations on the two generic variables. The computation of
a composite of lambdas then follows from ordinary β and congruence.
-/
namespace RSTT.Ordinary

/-- Insert the ambient boundary assumption below one branch. -/
def overBranch {S : Signature} {T : Language S} {n m : Nat} {B : Base T n}
    {Γ : Ctx S n m} {K : Cube S} (δ : Shape K) {θ : Shape K} {z : Judgment S (n+1) m}
    (w : WF B.cube B.faces) (d : Derivation (B.over θ) (Γ.ps .weaken) z) :
    Derivation ((B.over δ).add (θ.atPoint (.var 0))) (Γ.ps .weaken) z := by
  have v := (BaseMap.enter (B := B) w δ).wf.cons (θ.atPoint_form (.var 0))
  refine d.changeFaces v ?_
  intro p i
  cases i with
  | here => exact bySlot v .here
  | there j => exact bySlot v (.there (.there j))

namespace JudgmentalIso

variable {S : Signature} {T : Language S} {n m : Nat} {B : Base T n} {Γ : Ctx S n m}
  {L R : Ty S n m} {f g : Tm S n (m+1)}

def composeBodies (u : HasType B (Γ.snoc L) f (R.sub TSub.shift))
    (v : HasType B (Γ.snoc R) g (L.sub TSub.shift))
    (e : TmEq B (Γ.snoc L) (g.sub (TSub.snoc TSub.shift f)) (.var 0) (L.sub TSub.shift)) :
    TmEq B Γ (.compose (.lam g) (.lam f)) .identity (.arrow L L) := by
  let w := u.regular.ctx
  let h := (TypedSubst.shift w).snoc (A := R) u
  let k := Derivation.lam v.regular.ctx.openCtx.2 v
  have b := v.expandLam.replaceEq h
  simp only [Tm.expand, Tm.sub, Tm.sub_comp, Ty.sub_comp, TSub.lift_comp, TSub.shift_snoc] at b
  have a := (Derivation.refl (k.weaken w)).appCongr u.expandLam
  rw [Ty.sub_comp _ (TSub.lift TSub.shift), TSub.lift_one_arg,
    Ty.sub_comp, TSub.shift_snoc] at a
  exact .lamEq w.openCtx.2 (.trans a (.trans b e))

def ofBodies (u : HasType B (Γ.snoc L) f (R.sub TSub.shift))
    (v : HasType B (Γ.snoc R) g (L.sub TSub.shift))
    (e : TmEq B (Γ.snoc L) (g.sub (TSub.snoc TSub.shift f)) (.var 0) (L.sub TSub.shift))
    (d : TmEq B (Γ.snoc R) (f.sub (TSub.snoc TSub.shift g)) (.var 0) (R.sub TSub.shift)) :
    JudgmentalIso B Γ L R (.lam f) (.lam g) :=
  ⟨.lam u.regular.ctx.openCtx.2 u, .lam v.regular.ctx.openCtx.2 v,
    composeBodies u v e, composeBodies v u d⟩

end JudgmentalIso
end RSTT.Ordinary
