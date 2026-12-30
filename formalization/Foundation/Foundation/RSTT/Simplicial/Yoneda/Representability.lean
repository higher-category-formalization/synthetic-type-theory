import Foundation.RSTT.Simplicial.Yoneda.Yoneda

/-!
# Representability and initial elements (RS 9.10)

Keep a representative and a candidate universal element explicit.
No universe of families or propositional truncation is required.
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

namespace Yoneda
open InitialFiber

def pointwise (A : Ty sig n m) (a : Tm sig n m) (P : Ty sig n (m+1)) (g : Tm sig n m) :=
  Ty.pi A ((outgoing A a).isEquiv P g.expand)

theorem pointwise_sub (A : Ty sig n m) (a : Tm sig n m) (P : Ty sig n (m+1))
    (g : Tm sig n m) (σ : TSub sig n m l) :
    (pointwise A a P g).sub σ =
      pointwise (A.sub σ) (a.sub σ) (P.sub (TSub.lift σ)) (g.sub σ) := by
  rw [pointwise, Ty.sub, Ty.isEquiv_sub, outgoing_sub, Tm.expand_sub]
  rfl

def pointwiseAt (e : Witness B Γ (pointwise A a P g)) (s : HasType B Γ x A) :
    Witness B Γ ((hom A a x).isEquiv (fiberAt P x) (g.app x)) := by
  have r := Derivation.app e.typed s
  rw [Ty.isEquiv_sub, outgoing_inst, Tm.expand_inst] at r
  exact r.witness

def pairInitial (p : IsType B (Γ.snoc A) P) (t : HasType B Γ a A)
    (v : HasType B Γ u (fiberAt P a))
    (e : Witness B (Γ.snoc A) (atTargets (A.sub TSub.shift) (P.sub (TSub.lift TSub.shift))
      (a.sub TSub.shift) (u.sub TSub.shift) (.var 0))) :
    Witness B Γ (isInitial (.sigma A P) (.pair a u)) := by
  let h := outForm (Derivation.pair t.regular.out p t v)
  have j := e.typed.expand
  simp only [fiberAt, Ty.reopen] at j
  refine Witness.lam ⟨_, h.isContr.splitBody (d := e.term.expand) ?_⟩
  rw [Ty.isContr_sub, outgoing, hom_sub, Ty.sub_comp, Tm.sub_comp, TSub.pack, TSub.shift_snoc]
  simp only [Ty.sub, Tm.sub, Ty.sub_comp, TSub.lift_comp, Tm.sub_comp] at j ⊢
  exact j

def initialTargets (c : Covariant B Γ A P) (_t : HasType B Γ a A)
    (_v : HasType B Γ u (fiberAt P a)) (s : HasType B Γ x A)
    (e : Witness B Γ (isInitial (.sigma A P) (.pair a u))) :
    Witness B Γ (atTargets A P a u x) := by
  let d := c.family.instantiate s.regular.ctx s
  have z := d.newest
  rw [Ty.inst_sub] at z
  let q := Derivation.pair (s.regular.out.wk d) (c.wk d).family (s.wk d) z
  have k := InitialObject.initialWk e d
  rw [Ty.sub] at k
  have l := initialAt k q
  unfold atTargets
  simp only [Ty.sub]
  exact l.lam

/-- From an initial element to the equivalence of each component of yon. -/
def universalAt (c : Covariant B Γ A P) (t : HasType B Γ a A)
    (v : HasType B Γ u (fiberAt P a)) (s : HasType B Γ x A)
    (e : Witness B Γ (isInitial (.sigma A P) (.pair a u))) :
    Witness B Γ ((hom A a x).isEquiv (fiberAt P x) ((send c.proof.term u).app x)) :=
  toEquiv c t v s ((sendBeta c t v s).expandEq.trans (actionBeta c t v s))
    (initialTargets c t v s e)

def universal (c : Covariant B Γ A P) (t : HasType B Γ a A)
    (v : HasType B Γ u (fiberAt P a)) (e : Witness B Γ (isInitial (.sigma A P) (.pair a u))) :
    Witness B Γ (pointwise A a P (send c.proof.term u)) := by
  let h := t.regular.out
  have i := InitialObject.initialWk e h
  rw [Ty.sub, Tm.sub] at i
  have k := universalAt (c.wk h) (t.wk h) (wkVal v h) h.newest i
  rw [fiberAt, Ty.reopen] at k
  rw [pointwise, Tm.expand, send_sub]
  exact k.lam

/-- A pointwise equivalence determines an initial element at the identity. -/
def representedAt (c : Covariant B Γ A P) (S : Witness B Γ (isSegal A))
    (t : HasType B Γ a A) (j : HasType B Γ g (maps A a P))
    (e : Witness B Γ (pointwise A a P g)) (s : HasType B Γ x A) (w : WeakFunext B Γ) :
    Witness B Γ (atTargets A P a (atId a g) x) :=
  let h := atObject c S t j s w
  let d := c.family.instantiate t.regular.ctx s
  let k := Witness.moveEquiv (homForm t s) d h.reverse (pointwiseAt e s)
  toInitial c t (value t j) s (actionBeta c t (value t j) s) k

def represented (c : Covariant B Γ A P) (S : Witness B Γ (isSegal A))
    (t : HasType B Γ a A) (j : HasType B Γ g (maps A a P))
    (e : Witness B Γ (pointwise A a P g)) (w : WeakFunext B Γ) :
    Witness B Γ (isInitial (.sigma A P) (.pair a (atId a g))) := by
  let h := t.regular.out
  have k := e.wk h
  rw [pointwise_sub] at k
  have z := representedAt (c.wk h) (wkSegal S h) (t.wk h) (weakenMap j h) k h.newest (w.wk h)
  rw [← atId_sub] at z
  exact pairInitial c.family t (value t j) z

/-- The unreduced application of yon is itself pointwise invertible. -/
def universalYon (c : Covariant B Γ A P) (t : HasType B Γ a A)
    (v : HasType B Γ u (fiberAt P a)) (e : Witness B Γ (isInitial (.sigma A P) (.pair a u))) :
    Witness B Γ (pointwise A a P ((yon c.proof.term).app u)) := by
  let r := universal c t v e
  let b := (yonBeta c t v).expandEq
  exact (Witness.moveEquiv (outForm t) c.family b.sym.toPath r.typed.expand.witness).lam

end Yoneda
end RSTT.Simplicial.Segal
