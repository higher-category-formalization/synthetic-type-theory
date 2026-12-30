import Foundation.RSTT.Ordinary.Structural

/-!
# Simultaneous change of base and ordinary context

The ordinary components already live over the target point context.
Composition must first act on them by the second point substitution.
The laws concern syntax and hence the indices of derivations. Different
ways of constructing a proof tree need not give the same tree.
-/
namespace RSTT.Ordinary

structure Subst (S : Signature) (n m k l : Nat) where
  points : PSub S n k
  terms : TSub S k m l

variable {S : Signature} {T : Language S} {n m k l i j r s : Nat}
  {B : Base T n} {Γ : Ctx S n m} {U : Base T k} {Θ : Ctx S k l}
  {V : Base T i} {Ω : Ctx S i j}

namespace Subst

def id : Subst S n m n m := ⟨Point.var, Tm.var⟩

def comp (f : Subst S n m k l) (g : Subst S k l i j) : Subst S n m i j :=
  ⟨PSub.comp f.points g.points, TSub.comp (TSub.ps g.points f.terms) g.terms⟩

def act (f : Subst S n m k l) (z : Judgment S n m) : Judgment S k l :=
  (z.ps f.points).sub f.terms

@[simp] theorem id_comp (f : Subst S n m k l) : comp id f = f := rfl

@[simp] theorem comp_id (f : Subst S n m k l) : comp f id = f := by
  have e : TSub.ps Point.var f.terms = f.terms := funext fun a => (f.terms a).ps_id
  simp only [comp, id, PSub.comp_id, e, TSub.comp_id]

theorem assoc (f : Subst S n m k l) (g : Subst S k l i j) (h : Subst S i j r s) :
    comp (comp f g) h = comp f (comp g h) := by
  simp only [comp, PSub.comp_assoc]
  congr 1
  funext a
  simp only [TSub.comp, TSub.ps, Tm.mixed, Tm.ps_comp, Tm.sub_comp]

@[simp] theorem act_id (z : Judgment S n m) : act id z = z := by
  rw [act, id, Judgment.ps_id, Judgment.sub_id]

theorem act_comp (f : Subst S n m k l) (g : Subst S k l i j) (z : Judgment S n m) :
    g.act (f.act z) = (f.comp g).act z := by
  cases z <;> simp only [act, comp, Judgment.ps, Judgment.sub, Ty.mixed, Tm.mixed,
    Tm.ps_comp, Ty.ps_comp, Ty.sub_comp, Tm.sub_comp]

structure Typed (B : Base T n) (Γ : Ctx S n m) (U : Base T k) (Θ : Ctx S k l)
    (f : Subst S n m k l) where
  base : BaseMap B U f.points
  terms : TypedSubst U (Γ.ps f.points) Θ f.terms

def Typed.id (w : WFContext B Γ) : Typed B Γ B Γ .id := by
  refine ⟨.id w.wf, ?_⟩
  simp only [Subst.id, Ctx.ps_id]
  exact .id w

def Typed.comp {f : Subst S n m k l} {g : Subst S k l i j}
    (a : Typed B Γ U Θ f) (b : Typed U Θ V Ω g) : Typed B Γ V Ω (f.comp g) where
  base := a.base.comp b.base
  terms := {
    target := b.terms.target
    vars x := by
      have d := ((a.terms.vars x).rebase b.base).replace b.terms
      simp only [Judgment.ps, Judgment.sub, Ctx.lookup_ps, Ty.mixed,
        Ty.ps_comp, Ty.sub_comp] at d
      rw [Ctx.lookup_ps]
      exact d
  }

end Subst

def Derivation.reindex {f : Subst S n m k l} {z : Judgment S n m}
    (d : Derivation B Γ z) (a : Subst.Typed B Γ U Θ f) : Derivation U Θ (f.act z) :=
  (d.rebase a.base).replace a.terms

end RSTT.Ordinary
