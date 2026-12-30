import Foundation.RSTT.Simplicial.Yoneda.OrdinaryExt
import Foundation.RSTT.Simplicial.Covariant.Naturality

/-! Initial objects and evaluation of sections (RS 9.6–9.7). -/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m}
  {A D E : Ty sig n m} {x y z f g h a b c d u v i j k : Tm sig n m}
  {I : Cube sig} {K : Shape I} {p : Point sig (n+1)}
  {l : Nat} {Δ : Ctx sig n l} {σ : TSub sig n m l}
  {Y : Ty sig (n+1) m} {P : Ty sig n (m+1)} {s : Point sig n}

def isInitial (A : Ty sig n m) (a : Tm sig n m) := Ty.pi A (outgoing A a).isContr

theorem isInitial_sub (A : Ty sig n m) (a : Tm sig n m) (σ : TSub sig n m l) :
    (isInitial A a).sub σ = isInitial (A.sub σ) (a.sub σ) := by
  rw [isInitial, Ty.sub, Ty.isContr_sub, outgoing_sub]
  rfl

def initialType (s : HasType B Γ a A) : IsType B Γ (isInitial A a) :=
  .piF s.regular.out (outForm s).isContr

def initialAt (t : Witness B Γ (isInitial A a)) (b : HasType B Γ x A) :
    Contr B Γ (hom A a x) := by
  have k := Derivation.app t.typed b
  rw [Ty.isContr_sub, outgoing_inst] at k
  exact k.witness

def via (t x : Tm sig n m) := (t.app x).fst

def viaEdge (s : HasType B Γ a A) (t : Witness B Γ (isInitial A a)) (b : HasType B Γ x A) :
    Edge B Γ A a x (via t.term x) := by
  have k := Derivation.app t.typed b
  rw [Ty.isContr_sub, outgoing_inst] at k
  exact ⟨s, b, .fst k⟩

def Covariant.congr (c : Covariant B Γ A P) (r : Edge B Γ A x y f) (s : Edge B Γ A x y g)
    (e : Path B Γ (hom A x y) f g) (b : HasType B Γ u (fiberAt P x)) :
    Path B Γ (fiberAt P y) (action c.proof.term f u) (action c.proof.term g u) := by
  let t := r.arrow.regular.out
  have h := t.newest
  rw [hom_sub] at h
  let k := Edge.mk (r.src.wk t) (s.tgt.wk t) h
  have v := b.wk t
  rw [Judgment.sub, fiberAt, Ty.inst_sub] at v
  have j := e.onBody (D := fiberAt P y)
    (d := action (c.proof.term.sub TSub.shift) (.var 0) (u.sub TSub.shift))
    (by rw [fiberAt, Ty.inst_sub]; exact (c.wk t).act k v)
  rw [action_sub, action_sub, Tm.drop_inst, Tm.drop_inst, Tm.drop_inst, Tm.drop_inst] at j
  exact j

namespace InitialObject

def eval (a : Tm sig n m) := Tm.lam (.app (.var 0) (a.sub TSub.shift))
def sectionOf (c t u : Tm sig n m) := Tm.lam (action (c.sub TSub.shift)
  (via (t.sub TSub.shift) (.var 0)) (u.sub TSub.shift))
def extend (c t : Tm sig n m) :=
  Tm.lam (sectionOf (c.sub TSub.shift) (t.sub TSub.shift) (.var 0))

theorem eval_sub (a : Tm sig n m) (σ : TSub sig n m l) :
    (eval a).sub σ = eval (a.sub σ) := by
  rw [eval, Tm.sub, Tm.sub, Tm.shift_sub]; rfl

theorem section_sub (c t u : Tm sig n m) (σ : TSub sig n m l) :
    (sectionOf c t u).sub σ = sectionOf (c.sub σ) (t.sub σ) (u.sub σ) := by
  simp only [sectionOf, Tm.sub, action_sub, via, Tm.shift_sub]
  rfl

theorem extend_sub (c t : Tm sig n m) (σ : TSub sig n m l) :
    (extend c t).sub σ = extend (c.sub σ) (t.sub σ) := by
  rw [extend, Tm.sub, section_sub, Tm.shift_sub, Tm.shift_sub]; rfl

variable (c : Covariant B Γ A P) (s : HasType B Γ a A) (t : Witness B Γ (isInitial A a))

def evaluationBody (p : IsType B (Γ.snoc A) P) (s : HasType B Γ a A) :
    HasType B (Γ.snoc (.pi A P)) (.app (.var 0) (a.sub TSub.shift))
      ((fiberAt P a).sub TSub.shift) := by
  let l := Derivation.piF s.regular.out p
  have h := l.newest
  rw [Ty.sub] at h
  rw [fiberAt, Ty.inst_sub]
  exact .app h (s.wk l)

def evaluation (p : IsType B (Γ.snoc A) P) (s : HasType B Γ a A) :
    HasType B Γ (eval a) ((Ty.pi A P).arrow (fiberAt P a)) :=
  .lam (.piF s.regular.out p) (evaluationBody p s)

def evalBeta (s : HasType B Γ a A) (k : HasType B Γ f (.pi A P)) :
    TmEq B Γ (.app (eval a) f) (f.app a) (fiberAt P a) := by
  have e := Derivation.piBeta k.regular.out (evaluationBody k.regular.out.openPi.2 s) k
  rw [Ty.drop_inst, Tm.sub, Tm.drop_inst] at e
  exact e

def initialWk (t : Witness B Γ (isInitial A a)) (r : IsType B Γ D) :
    Witness B (Γ.snoc D) (isInitial (A.sub TSub.shift) (a.sub TSub.shift)) :=
  ⟨t.term.sub TSub.shift, by rw [← isInitial_sub]; exact t.typed.wk r⟩

include c s t

def sectionBody (v : HasType B Γ u (fiberAt P a)) :
    HasType B (Γ.snoc A) (action (c.proof.term.sub TSub.shift)
      (via (t.term.sub TSub.shift) (.var 0)) (u.sub TSub.shift)) P := by
  let h := s.regular.out
  let r := viaEdge (s.wk h) (initialWk t h) h.newest
  have b := v.wk h
  rw [Judgment.sub, fiberAt, Ty.inst_sub] at b
  have j := (c.wk h).act r b
  rw [fiberAt, Ty.reopen] at j
  exact j

def sectionTyped (v : HasType B Γ u (fiberAt P a)) :
    HasType B Γ (sectionOf c.proof.term t.term u) (.pi A P) :=
  .lam s.regular.out (sectionBody c s t v)

def sectionBeta (v : HasType B Γ u (fiberAt P a)) (b : HasType B Γ x A) :
    TmEq B Γ (.app (sectionOf c.proof.term t.term u) x) (action c.proof.term (via t.term x) u)
      (fiberAt P x) := by
  have e := Derivation.piBeta s.regular.out (sectionBody c s t v) b
  simp only [action_sub, via, Tm.sub, Tm.drop_inst] at e
  exact e

def extendBody :
    HasType B (Γ.snoc (fiberAt P a))
      (sectionOf (c.proof.term.sub TSub.shift) (t.term.sub TSub.shift) (.var 0))
      ((Ty.pi A P).sub TSub.shift) := by
  let h := c.family.instantiate s.regular.ctx s
  have v := h.newest
  rw [Ty.inst_sub] at v
  rw [Ty.sub]
  exact sectionTyped (c.wk h) (s.wk h) (initialWk t h) v

def extension : HasType B Γ (extend c.proof.term t.term) ((fiberAt P a).arrow (.pi A P)) :=
  .lam (c.family.instantiate s.regular.ctx s) (extendBody c s t)

def extendBeta (v : HasType B Γ u (fiberAt P a)) :
    TmEq B Γ (.app (extend c.proof.term t.term) u) (sectionOf c.proof.term t.term u) (.pi A P) := by
  have e := Derivation.piBeta v.regular.out (extendBody c s t) v
  rw [Ty.drop_inst, section_sub, Tm.drop_inst, Tm.drop_inst] at e
  exact e

def compute (v : HasType B Γ u (fiberAt P a)) :
    Path B Γ (fiberAt P a) ((eval a).app ((extend c.proof.term t.term).app u)) u := by
  let i := viaEdge s t s
  let p := (initialAt t s).join i.arrow (idEdge s).arrow
  let e := (evaluation c.family s).arrowCongr (extendBeta c s t v)
  let h := e.trans ((evalBeta s (sectionTyped c s t v)).trans (sectionBeta c s t v s))
  exact h.toPath.concat ((c.congr i (idEdge s) p v).concat (c.unit s v))

def recover (w : WeakFunext B Γ) (j : HasType B Γ f (.pi A P)) :
    Path B Γ (.pi A P) ((extend c.proof.term t.term).app ((eval a).app f)) f := by
  let v := Derivation.app j s
  let e := ((extension c s t).arrowCongr (evalBeta s j)).trans (extendBeta c s t v)
  refine e.toPath.concat (Functions.ext w (sectionTyped c s t v) j ?_)
  let h := s.regular.out
  let r := viaEdge (s.wk h) (initialWk t h) h.newest
  have k := j.wk h
  rw [Judgment.sub, Ty.sub] at k
  have d := (c.wk h).sectionPath r k
  rw [fiberAt, Ty.reopen] at d
  exact d.changeEnds (sectionBody c s t v).expandLam.sym (.refl j.expand)

def inverse (w : WeakFunext B Γ) :
    Inverse B Γ (.pi A P) (fiberAt P a) (eval a) (extend c.proof.term t.term) := by
  let i := Derivation.piF s.regular.out c.family
  let j := c.family.instantiate s.regular.ctx s
  have u := i.newest
  have v := j.newest
  rw [Ty.sub] at u
  rw [Ty.inst_sub] at v
  apply Functions.inverse w (evaluation c.family s) (extension c s t)
  · rw [Tm.expand, extend_sub, eval_sub, Ty.sub]
    exact recover (c.wk i) (s.wk i) (initialWk t i) (w.wk i) u
  · rw [Tm.expand, extend_sub, eval_sub, fiberAt, Ty.inst_sub]
    exact compute (c.wk j) (s.wk j) (initialWk t j) v

def theorem97 (w : WeakFunext B Γ) :
    Witness B Γ ((Ty.pi A P).isEquiv (fiberAt P a) (eval a)) :=
  (inverse c s t w).equiv

end InitialObject
end RSTT.Simplicial.Segal
