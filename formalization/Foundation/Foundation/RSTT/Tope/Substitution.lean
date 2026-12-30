import Foundation.RSTT.Tope.Syntax
import Foundation.RSTT.Cube.Substitution

/-!
# The point action on topes and lists of hypotheses

In the equality rule of Figure 2, a substitution in the ambient context
must first be lifted through a fresh point. See `Tope.subst_inst`.
-/
namespace RSTT

variable {S : Signature} {n m k : Nat}

namespace Tope

/-- Substitute an entire tuple of points simultaneously. -/
def subst (σ : PSub S n m) : Tope S n → Tope S m
  | .top => .top
  | .bot => .bot
  | .conj p q => .conj (p.subst σ) (q.subst σ)
  | .disj p q => .disj (p.subst σ) (q.subst σ)
  | .eq s t => .eq (s.subst σ) (t.subst σ)
  | .rel r s t => .rel r (s.subst σ) (t.subst σ)

def rename (r : Ren n m) (p : Tope S n) : Tope S m := p.subst (PSub.ofRen r)
def inst (s : Point S n) (p : Tope S (n+1)) : Tope S n := p.subst (PSub.single s)

@[simp] theorem subst_id (p : Tope S n) : p.subst Point.var = p := by
  induction p <;> simp [subst, Point.subst_id, *]

theorem subst_comp (p : Tope S n) (σ : PSub S n m) (τ : PSub S m k) :
    (p.subst σ).subst τ = p.subst (PSub.comp σ τ) := by
  induction p <;> simp [subst, Point.subst_comp, *]

@[simp] theorem rename_id (p : Tope S n) : p.rename id = p :=
  p.subst_id

theorem rename_comp (p : Tope S n) (r : Ren n m) (u : Ren m k) :
    (p.rename r).rename u = p.rename (Ren.comp r u) := by
  unfold rename
  rw [subst_comp]; rfl

theorem subst_inst (p : Tope S (n+1)) (s : Point S n) (σ : PSub S n m) :
    (p.inst s).subst σ = (p.subst (PSub.lift σ)).inst (s.subst σ) := by
  unfold inst
  rw [subst_comp, subst_comp, PSub.lift_single]

@[simp] theorem inst_weaken (p : Tope S n) (s : Point S n) :
    (p.subst PSub.weaken).inst s = p := by
  unfold inst
  rw [subst_comp]
  exact p.subst_id

end Tope

namespace TopeCtx

def subst (σ : PSub S n m) (Φ : TopeCtx S n) : TopeCtx S m :=
  Φ.map (Tope.subst σ)

def rename (r : Ren n m) (Φ : TopeCtx S n) : TopeCtx S m :=
  subst (PSub.ofRen r) Φ

@[simp] theorem subst_id (Φ : TopeCtx S n) : subst Point.var Φ = Φ := by
  induction Φ <;> simp_all [subst]

theorem subst_comp (Φ : TopeCtx S n) (σ : PSub S n m) (τ : PSub S m k) :
    subst τ (subst σ Φ) = subst (PSub.comp σ τ) Φ := by
  simp [subst, List.map_map, Function.comp_def, Tope.subst_comp]

@[simp] theorem rename_id (Φ : TopeCtx S n) : rename id Φ = Φ :=
  subst_id Φ

theorem rename_comp (Φ : TopeCtx S n) (r : Ren n m) (u : Ren m k) :
    rename u (rename r Φ) = rename (Ren.comp r u) Φ := by
  unfold rename
  rw [subst_comp]; rfl

end TopeCtx

variable {Ξ : CubeCtx S n} {Υ : CubeCtx S m} {Φ : TopeCtx S n}
  {p : Tope S n} {σ : PSub S n m} {r : Ren n m}

theorem Form.subst (d : Form Ξ p) (h : TypedSub Ξ Υ σ) : Form Υ (p.subst σ) := by
  induction d with
  | top => exact .top
  | bot => exact .bot
  | conj _ _ a b => exact .conj a b
  | disj _ _ a b => exact .disj a b
  | eq a b => exact .eq (a.subst h) (b.subst h)
  | rel f a b => exact .rel f (a.subst h) (b.subst h)

theorem Form.rename (d : Form Ξ p) (h : TypedRen Ξ Υ r) : Form Υ (p.rename r) :=
  d.subst h.toSub

theorem Form.inst {I : Cube S} {s : Point S n} {p : Tope S (n+1)}
    (d : Form (Ξ.push I) p) (h : Typed Ξ s I) : Form Ξ (p.inst s) :=
  d.subst (.single h)

theorem WF.subst (d : WF Ξ Φ) (h : TypedSub Ξ Υ σ) : WF Υ (TopeCtx.subst σ Φ) := by
  intro q mem
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
  exact (d _ hp).subst h

theorem WF.rename (d : WF Ξ Φ) (h : TypedRen Ξ Υ r) : WF Υ (TopeCtx.rename r Φ) :=
  d.subst h.toSub

end RSTT
