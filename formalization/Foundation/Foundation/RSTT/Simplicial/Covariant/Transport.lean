import Foundation.RSTT.Simplicial.Covariant.DiscretePaths

/-!
# Directed transport and dependent arrows (RS 8.14–8.17)

The term for transport is deliberately small. It applies the covariance
witness to the split start and reads the chosen lift at one. Its syntax
depends on neither typing derivations nor a proof of Segalness.
-/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m}
  {A D E : Ty sig n m} {x y z f g h a b c d u v i j k : Tm sig n m}
  {I : Cube sig} {K : Shape I} {p : Point sig (n+1)}
  {l : Nat} {Δ : Ctx sig n l} {σ : TSub sig n m l}
  {Y : Ty sig (n+1) m} {P : Ty sig n (m+1)} {s : Point sig n}

variable {Q : Ty sig n (m+1)} {w : Tm sig n m}

def chosenLift (c f u : Tm sig n m) :=
  (c.app (.pair (.extLam line f.openSection) u)).fst

def action (c f u : Tm sig n m) := (chosenLift c f u).eval one

theorem action_sub (c f u : Tm sig n m) (σ : TSub sig n m l) :
    (action c f u).sub σ = action (c.sub σ) (f.sub σ) (u.sub σ) := by
  simp only [action, chosenLift, Tm.sub, Tm.openSection_sub]

theorem action_ps {j : Nat} (c f u : Tm sig n m) (ρ : PSub sig n j) :
    (action c f u).ps ρ = action (c.ps ρ) (f.ps ρ) (u.ps ρ) := by
  simp only [action, chosenLift, Tm.openSection, Tm.ps, Tm.ps_comp, PSub.weaken_lift]
  rfl

def edgeLow (r : Edge B Γ A x y f) :
    TmEq (B.over lo) (Γ.ps .weaken) f.openSection (x.ps .weaken) (A.ps .weaken) :=
  let w := r.src.regular.ctx.wf
  ((r.arrow.openBoundary w).restrict w (.unionLeft lo hi)).trans (endpoints r.src r.tgt).first

def edgeHigh (r : Edge B Γ A x y f) :
    TmEq (B.over hi) (Γ.ps .weaken) f.openSection (y.ps .weaken) (A.ps .weaken) :=
  let w := r.src.regular.ctx.wf
  ((r.arrow.openBoundary w).restrict w (.unionRight lo hi)).trans (endpoints r.src r.tgt).second

namespace Covariant
variable (c : Covariant B Γ A P) (r : Edge B Γ A x y f) (a : HasType B Γ u (fiberAt P x))
include c r a

def chosen : HasType B Γ (chosenLift c.proof.term f u) (liftAt (through P f.openSection) u) := by
  let w := a.regular.ctx
  let t := Derivation.shapeLam w r.arrow.openSection
  let b := Diagram.openBeta w r.arrow.openSection
  have l := ((b.restrict w.wf ⟨.truth⟩).trans (edgeLow r)).atMember typedZero
    ⟨w.wf, .refl typedZero⟩
  simp only [Judgment.ps, Tm.openSection, Tm.ps, Ty.ps_comp, Tm.ps_comp,
    PSub.weaken_single, Ty.ps_id, Tm.ps_id] at l
  have v : HasType B Γ u ((initialFiber P).sub (TSub.one (.extLam line f.openSection))) := by
    rw [initialFiber_inst]
    exact .conv a (.tySym (c.family.fiberEq l))
  let k := initialForm c.family
  let z := Derivation.pair t.regular.out k t v
  have h := Derivation.app c.proof.typed z
  rw [Ty.isContr_sub, liftFamily_inst] at h
  let e := (Derivation.fstBeta t.regular.out k t v).openEq.trans b
  let i := (c.family.rebase (.enter w.wf line)).fiberEq e
  have j := (Derivation.sndBetaOf k t v).rebase (.enter w.wf lo)
  rw [Judgment.ps, initialFiber_inst] at j
  let m := (c.family.rebase (.enter w.wf line)).fiberEq
    (Derivation.fstBeta t.regular.out k t v).openEq
  exact .conv (.fst h) (.extEq ⟨.truth⟩ w i (.eqConv j
    (.tySym (.tyTrans (m.restrict w.wf ⟨.truth⟩) (alongEq c.family (lineLow t))))))

def act : HasType B Γ (action c.proof.term f u) (fiberAt P y) :=
  (edgeAlong c.family r a).atOne (c.chosen r a)

def trans : HasType B Γ (.extLam line (chosenLift c.proof.term f u).openSection)
    (overHom (through P f.openSection) u (action c.proof.term f u)) :=
  let d := edgeAlong c.family r a
  (d.both (c.act r a)).intro (c.chosen r a).openSection (d.closedBoundary (c.chosen r a))

def classify (b : HasType B Γ v (fiberAt P y))
    (h : HasType B Γ g (overHom (through P f.openSection) u v)) :
    Path B Γ (fiberAt P y) (action c.proof.term f u) v := by
  let t := c.total r a
  let d := (edgeAlong c.family r a).family
  let k := c.act r a
  have i : HasType B Γ (.extLam line (chosenLift c.proof.term f u).openSection) ((toTarget (through P f.openSection) u).sub
      (TSub.one (action c.proof.term f u))) := by
    rw [toTarget_inst]
    exact c.trans r a
  have j : HasType B Γ g ((toTarget (through P f.openSection) u).sub (TSub.one v)) := by
    rw [toTarget_inst]
    exact h
  let q := t.join (.pair k.regular.out d k i) (.pair b.regular.out d b j)
  let e := Derivation.fstBeta k.regular.out d k i
  let w := Derivation.fstBeta b.regular.out d b j
  have z := t.center.regular.out.newest
  rw [lifts_sub] at z
  have m := q.onBody (D := fiberAt P y) (d := .fst (.var 0)) (.fst z)
  exact m.changeEnds e w

/-- 8.15 in the direction from an endpoint path to a dependent arrow. -/
def encodeEquiv (b : HasType B Γ v (fiberAt P y)) :
    Witness B Γ ((Ty.path (fiberAt P y) (action c.proof.term f u) v).isEquiv
      (overHom (through P f.openSection) u v)
      (.pathMap (fiberAt P y) (action c.proof.term f u) (toTarget (through P f.openSection) u)
        (.extLam line (chosenLift c.proof.term f u).openSection) v)) := by
  rw [← toTarget_inst]
  exact Total.pathMapEquiv (c.total r a) (c.act r a)
    (by rw [toTarget_inst]; exact c.trans r a) b

/-- 8.15 in the direction printed in the paper. Abstract the comparison
of the chosen and supplied lifts over the target and its witness. -/
def classifyEquiv (b : HasType B Γ v (fiberAt P y)) :
    Σ k : Witness B Γ ((overHom (through P f.openSection) u v).arrow
      (.path (fiberAt P y) (action c.proof.term f u) v)),
      Witness B Γ ((overHom (through P f.openSection) u v).isEquiv
        (.path (fiberAt P y) (action c.proof.term f u) v) k.term) := by
  let X := (edgeAlong c.family r a).family
  let D := b.regular.out
  let Z := c.act r a
  let H : Contr B Γ (.sigma (fiberAt P y) ((fiberAt P y).fromPoint (action c.proof.term f u))) :=
    PathEnd.left.contractible Z
  let L := c.total r a
  let d := (c.wk D).wk X
  let s := (r.wk D).wk X
  have v' := D.newest.wk X
  have z := (a.wk D).wk X
  simp only [Judgment.sub, fiberAt, Ty.inst_sub] at z v'
  have eq : TSub.shift (S := sig) (n := n+1) (m := m) =
      TSub.ps PSub.weaken (TSub.shift (n := n)) := rfl
  have j := d.classify s z v' (g := .var 0) (by
    have h := X.newest
    conv at h =>
      arg 4
      rw [toTarget, overHom_sub, eq, through_sub, through_sub, Tm.openSection_sub, Tm.openSection_sub]
    exact h)
  have M : HasType B (Γ.snoc (fiberAt P y)) (.lam j.term)
      ((toTarget (through P f.openSection) u).arrow
        ((fiberAt P y).fromPoint (action c.proof.term f u))) := by
    apply Derivation.lam X
    simp only [Ty.fromPoint, Ty.sub, action_sub, fiberAt, Ty.inst_sub]
    exact j.typed
  have k := M.replace (.one b.regular.ctx b)
  have e := Total.equivAt L H M b
  simp only [Judgment.sub, Ty.arrow_sub, toTarget_inst, Ty.fromPoint_inst] at k e
  exact ⟨k.witness, e⟩

end Covariant
end RSTT.Simplicial.Segal
