import Foundation.RSTT.Ordinary

/-!
Generic downstream checks. No interval or model imports are needed.
-/
open RSTT RSTT.Ordinary
namespace Tests.Ordinary.Structural

variable {S : Signature} {T : Language S} {n m k l i j : Nat}
  {B : Base T n} {Γ : Ctx S n m} {U : Base T k} {Θ : Ctx S k l}
  {V : Base T i} {Ω : Ctx S i j} {z : Judgment S n m}
  {A C : Ty S n m} {p q : Tope S n}

example (d : Derivation B Γ z) : Derivation B Γ z := by
  have r := d.reindex (.id d.regular.ctx)
  rw [Subst.act_id] at r
  exact r

example {f : Subst S n m k l} {g : Subst S k l i j}
    (a : Subst.Typed B Γ U Θ f) (b : Subst.Typed U Θ V Ω g) (d : Derivation B Γ z) :
    Derivation V Ω (g.act (f.act z)) := by
  rw [Subst.act_comp]
  exact d.reindex (a.comp b)

example (d : Derivation ((B.add p).add q) Γ z) (h : Holds B p) (k : Holds B q) :
    Derivation B Γ z :=
  (d.exchangeFaces.cut (h.weaken (k.proof.form))).cut k

example (d : Derivation ((B.add p).add p) Γ z) : Derivation (B.add p) Γ z :=
  d.contractFaces

example (d : Derivation (B.add (.conj p q)) Γ z) :
    Derivation (B.add (.conj q p)) Γ z :=
  d.splitFaces.exchangeFaces.mergeFaces

example (a : IsType B Γ A) (c : IsType B Γ C) :
    HasType B ((Γ.snoc C).snoc (A.sub TSub.shift)) (.var 0)
      ((A.sub TSub.shift).sub TSub.shift) := by
  let w := Derivation.snoc a.regular.ctx a
  let source := Derivation.snoc w (c.weaken w)
  have h := (Derivation.var source 1).rename (.exchange a c)
  change HasType _ _ (.var 0)
    (((A.sub TSub.shift).sub TSub.shift).sub (.ofRen Ren.exchange)) at h
  rw [Ty.sub_comp A, Ty.sub_comp A] at h
  rw [Ty.sub_comp]
  exact h

-- Contract two copies of a declaration. The third declaration uses
-- both copies as endpoints and must change to Id x x.
example (a : IsType B Γ A) :
    WFContext B ((Γ.snoc A).snoc (.path (A.sub TSub.shift) (.var 0) (.var 0))) := by
  let w := Derivation.snoc a.regular.ctx a
  let v := Derivation.snoc w (a.weaken w)
  let h := Derivation.pathF (v.lookup 0) (.var v 1) (.var v 0)
  have t := h.rename (.contract a)
  change IsType _ _ (.path (((A.sub TSub.shift).sub TSub.shift).sub
    (.ofRen Ren.contract)) (.var 0) (.var 0)) at t
  rw [Ty.sub_comp _ TSub.shift (.ofRen Ren.contract)] at t
  change IsType _ _ (.path ((A.sub TSub.shift).sub Tm.var) _ _) at t
  rw [Ty.sub_id] at t
  exact .snoc w t

example {Δ : Ctx S n l} {σ τ : TSub S n m l}
    (h : Related B Γ B Δ σ τ) (w : WFContext B Γ) :
    Related B Γ B Δ σ σ :=
  h.trans (h.symm w) w

def bare : Base (Theory.empty .empty).bare 0 := ⟨CubeCtx.empty, []⟩

example : HasType bare .nil (.lam (.var 0)) (.pi .unit .unit) :=
  let u := Derivation.unitF (B := bare) (.nil .nil)
  .lam u (.var (.snoc (.nil .nil) u) 0)

end Tests.Ordinary.Structural
