import Foundation.RSTT.Simplicial.Covariant.Naturality

/-!
# Further consequences and the dual clause in 8.2

Use the same direction on the line. Fix the terminal value and bind
the initial one when expressing the contravariant condition.
-/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m}
  {A D E : Ty sig n m} {x y z f g h a b c d u v i j k : Tm sig n m}
  {I : Cube sig} {K : Shape I} {p : Point sig (n+1)}
  {l : Nat} {Δ : Ctx sig n l} {σ : TSub sig n m l}
  {Y : Ty sig (n+1) m} {P : Ty sig n (m+1)} {s : Point sig n}

variable {Q : Ty sig n (m+1)}

def fromSource (Y : Ty sig (n+1) m) (v : Tm sig n m) :=
  overHom (Y.sub TSub.shift) (.var 0) (v.sub TSub.shift)

def backLifts (Y : Ty sig (n+1) m) (v : Tm sig n m) (D : Ty sig n m) :=
  Ty.sigma D (fromSource Y v)

theorem fromSource_inst (Y : Ty sig (n+1) m) (u v : Tm sig n m) :
    (fromSource Y v).sub (TSub.one u) = overHom Y u v := by
  rw [fromSource, overHom_sub, Tm.drop_inst, TSub.ps_one, Ty.drop_inst]
  rfl

theorem backLifts_sub (Y : Ty sig (n+1) m) (v : Tm sig n m) (D : Ty sig n m) (σ : TSub sig n m l) :
    (backLifts Y v D).sub σ = backLifts (Y.sub (σ.ps .weaken)) (v.sub σ) (D.sub σ) := by
  rw [backLifts, Ty.sub, fromSource, overHom_sub, Tm.shift_sub, TSub.ps_lift, Ty.shift_sub]
  rfl

def backwards (P : Ty sig n (m+1)) (f : Tm sig n m) :=
  Ty.pi (fiberAt P (.eval f one))
    (backLifts ((through P f.openSection).sub TSub.shift) (.var 0)
      ((fiberAt P (.eval f zero)).sub TSub.shift)).isContr

def isContravariant (A : Ty sig n m) (P : Ty sig n (m+1)) :=
  Ty.pi (.diagram line A) (backwards (P.sub (TSub.lift TSub.shift)) (.var 0))

theorem backwards_sub (P : Ty sig n (m+1)) (f : Tm sig n m) (σ : TSub sig n m l) :
    (backwards P f).sub σ = backwards (P.sub (TSub.lift σ)) (f.sub σ) := by
  rw [backwards, Ty.sub, Ty.isContr_sub, backLifts_sub, TSub.ps_lift, Ty.shift_sub,
    Ty.shift_sub, through_sub, Tm.openSection_sub]
  simp only [backwards, fiberAt, Ty.inst_sub, Tm.sub]
  rfl

theorem isContravariant_sub (A : Ty sig n m) (P : Ty sig n (m+1)) (σ : TSub sig n m l) :
    (isContravariant A P).sub σ =
      isContravariant (A.sub σ) (P.sub (TSub.lift σ)) := by
  rw [isContravariant, Ty.sub, Ty.diagram_sub, backwards_sub, genericFamily]
  rfl

def backLiftsForm (h : IsType B (Γ.snoc A) P) (t : HasType B Γ f (.diagram line A))
    (b : HasType B Γ v (fiberAt P (.eval f one))) :
    IsType B Γ (backLifts (through P f.openSection) v (fiberAt P (.eval f zero))) := by
  let d := h.instantiate t.regular.ctx (lineStart t)
  have s := t.wk d
  have y := b.wk d
  have a := d.newest
  rw [Judgment.sub, Ty.diagram_sub] at s
  rw [Judgment.sub, fiberAt, Ty.inst_sub, Tm.sub] at y
  rw [Ty.inst_sub, Tm.sub] at a
  let k := ((lineAlong (familyWk h d) s a).both y).form
  have eq : TSub.shift (S := sig) (n := n+1) (m := m) =
      TSub.ps PSub.weaken (TSub.shift (n := n)) := rfl
  apply Derivation.sigmaF d
  rw [fromSource, eq, through_sub, Tm.openSection_sub]
  exact k

def backwardsForm (h : IsType B (Γ.snoc A) P) (t : HasType B Γ f (.diagram line A)) :
    IsType B Γ (backwards P f) := by
  let d := h.instantiate t.regular.ctx (lineEnd t)
  have s := t.wk d
  have b := d.newest
  rw [Judgment.sub, Ty.diagram_sub] at s
  rw [Ty.inst_sub, Tm.sub] at b
  have eq : TSub.shift (S := sig) (n := n+1) (m := m) =
      TSub.ps PSub.weaken (TSub.shift (n := n)) := rfl
  apply Derivation.piF d
  rw [eq, through_sub, Tm.openSection_sub, fiberAt, Ty.inst_sub, Tm.sub]
  exact (backLiftsForm (familyWk h d) s b).isContr

def contravarianceForm (h : IsType B (Γ.snoc A) P) : IsType B Γ (isContravariant A P) := by
  let d := Diagram.form line h.regular.ctx.openCtx.2
  have t := d.newest
  rw [Ty.diagram_sub] at t
  exact .piF d (backwardsForm (familyWk h d) t)

def backAt (c : Witness B Γ (isContravariant A P)) (t : HasType B Γ f (.diagram line A))
    (b : HasType B Γ v (fiberAt P (.eval f one))) :
    Contr B Γ (backLifts (through P f.openSection) v (fiberAt P (.eval f zero))) := by
  have h := Derivation.app c.typed t
  rw [backwards_sub, genericInst] at h
  have k := Derivation.app h b
  rw [Ty.isContr_sub, backLifts_sub, TSub.ps_one, Ty.drop_inst, Ty.drop_inst] at k
  exact k.witness

/-- Observation following 8.19. Only the target family needs covariance. -/
def discreteMaps (p : IsType B (Γ.snoc A) P) (c : Covariant B Γ A Q) (w : WeakFunext B Γ) :
    Witness B Γ (isDiscrete (fiberMap A P Q)) := by
  let a := p.regular.ctx.openCtx.2
  have d := (c.wk a).fiberDiscrete a.newest
  rw [fiberAt, Ty.reopen] at d
  have k := d.wk p
  rw [isDiscrete_sub] at k
  exact discretePi (p.arr c.family) (discretePi (c.family.wk p) k
    ⟨fun i z => w.atFamily (aboveTrans (.next .here) i) z⟩) w

end RSTT.Simplicial.Segal
