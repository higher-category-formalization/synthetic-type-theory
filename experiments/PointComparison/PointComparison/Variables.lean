import Foundation.RSTT.Variable.Derived.Extension

/-!
In the variable-only calculus, compare the evaluations of the newest
variable and then use (*) with an empty suffix. No hypothesis on the
generic behaviour of the function is needed.
-/
namespace RSTT.Variable

variable {S : Signature} {T : Theory S} {n m : Nat} {B : Base T n} {Γ : Ctx S n m}
  {I : Cube S} {ψ : Shape I} {F : Ty S (n+1) m} {f : Tm S n m} {s t : Point S n}

def Derivation.evalPoint (d : HasType B Γ f (.shapePi ψ F))
    (hs : Typed B.cube s I) (ht : Typed B.cube t I)
    (p : Holds B (ψ.atPoint s)) (q : Holds B (ψ.atPoint t)) (e : Holds B (.eq s t))
    (h : TyEq B Γ (F.ps (.single s)) (F.ps (.single t))) :
    TmEq B Γ (.eval f s) (.eval f t) (F.ps (.single s)) := by
  let w := Derivation.snoc d.regular.ctx d.regular.out
  have c := h.weaken w
  simp only [Judgment.sub, Ty.point_sub] at c
  have u : HasType B (Γ.snoc (.shapePi ψ F)) (.var 0)
      (.shapePi ψ (F.sub (TSub.ps .weaken TSub.shift))) := .var w 0
  have z := Derivation.star d .nil (.evalVar u hs ht p q e c)
  rw [← Ty.point_sub, Ty.sub_comp] at z
  change TmEq B Γ (.eval f s) (.eval f t) ((F.ps (.single s)).sub Tm.var) at z
  rw [Ty.sub_id] at z
  exact z

end RSTT.Variable
