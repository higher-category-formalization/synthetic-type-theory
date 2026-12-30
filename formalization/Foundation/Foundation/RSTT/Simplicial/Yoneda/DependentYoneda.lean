import Foundation.RSTT.Simplicial.Yoneda.InverseComposition
import Foundation.RSTT.Simplicial.Yoneda.Coslice

/-!
# Dependent Yoneda (RS 9.5) and the connection formula (9.9)

The family is presented on the coslice. Expose the curried evaluation
and compute its inverse at a specified pair by the connection.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S} {n m l : Nat}
  {B : Base T n} {Γ : Ctx S n m} {Θ : Ctx S n l}
  {A D E : Ty S n m} {P : Ty S n (m+1)}
  {x y u v p f : Tm S n m}

variable {C : Ty S n (m+1)} {a b g : Tm S n m}

def Derivation.curryIso (c : IsType B (Γ.snoc (.sigma A P)) C) :
    JudgmentalIso B Γ (Ty.pi (.sigma A P) C) (A.curried P C) .curryMap .uncurryMap :=
  ⟨c.curryMap, c.uncurryMap, c.uncurryComposeCurry, c.curryComposeUncurry⟩

def Derivation.uncurryIso (c : IsType B (Γ.snoc (.sigma A P)) C) :
    JudgmentalIso B Γ (A.curried P C) (Ty.pi (.sigma A P) C) .uncurryMap .curryMap :=
  ⟨c.uncurryMap, c.curryMap, c.curryComposeUncurry, c.uncurryComposeCurry⟩

def Derivation.curriedAt (h : TmEq B Γ f g (A.curried P C))
    (x : HasType B Γ a A) (y : HasType B Γ b (P.sub (TSub.one a))) :
    TmEq B Γ ((f.app a).app b) ((g.app a).app b) (C.sub (TSub.one (.pair a b))) := by
  have e := h.expandEq.expandEq.replaceEq (.two x y)
  rw [Ty.sub_comp, TSub.pack_two, Tm.two, Tm.two, Tm.expand_sub, Tm.expand_sub,
    Tm.expand_inst, Tm.expand_inst, Tm.expand_inst, Tm.expand_inst] at e
  exact e

def Derivation.curryAt (h : HasType B Γ f (.pi (.sigma A P) C))
    (x : HasType B Γ a A) (y : HasType B Γ b (P.sub (TSub.one a))) :
    TmEq B Γ ((f.curry.app a).app b) (f.app (.pair a b)) (C.sub (TSub.one (.pair a b))) := by
  let t := h.regular.out.openPi.1
  let r := h.expand.replace t.packSub
  have e := ((Derivation.lam t.openSigma.2 r).expandLam.expandEq.trans r.expandLam).replaceEq (.two x y)
  rw [Ty.sub_comp, Tm.sub_comp, TSub.pack_two, Tm.expand_inst, Tm.two, Tm.expand_sub,
    Tm.expand_inst, Tm.expand_inst] at e
  exact e

def Derivation.uncurryAt (c : IsType B (Γ.snoc (.sigma A P)) C)
    (h : HasType B Γ g (A.curried P C))
    (x : HasType B Γ a A) (y : HasType B Γ b (P.sub (TSub.one a))) :
    TmEq B Γ (g.uncurry.app (.pair a b)) ((g.app a).app b) (C.sub (TSub.one (.pair a b))) :=
  ((c.uncurry h).curryAt x y).sym.trans ((c.curryUncurry h).curriedAt x y)

end RSTT.Ordinary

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

def dependentEval (a : Tm sig n m) := Tm.compose (InitialObject.eval (root a)) .uncurryMap
def dependentYon (c t : Tm sig n m) := Tm.compose .curryMap (InitialObject.extend c t)

variable (S : Witness B Γ (isSegal A)) (t : HasType B Γ a A) (w : WeakFunext B Γ)
  (c : Covariant B Γ (coslice A a) P)

def evaluationAt (t : HasType B Γ a A) (p : IsType B (Γ.snoc (coslice A a)) P)
    (j : HasType B Γ g (A.curried (outgoing A a) P)) :
    TmEq B Γ ((dependentEval a).app g) (atId a g) (fiberAt P (root a)) := by
  let e := InitialObject.evaluation p (rootTyped t)
  let q := p.uncurryMap.composeAt e j
  exact q.trans ((e.arrowCongr (p.uncurryBeta j)).trans
    ((InitialObject.evalBeta (rootTyped t) (p.uncurry j)).trans (p.uncurryAt j t (idValue t))))

/-- Both forms are useful. In the uncurried form no currying equivalence is used. -/
def uncurried (S : Witness B Γ (isSegal A)) (t : HasType B Γ a A) (w : WeakFunext B Γ)
    (c : Covariant B Γ (coslice A a) P) :
    Inverse B Γ (.pi (coslice A a) P) (fiberAt P (root a)) (InitialObject.eval (root a))
      (InitialObject.extend c.proof.term (lemma98 S t w).term) :=
  InitialObject.inverse c (rootTyped t) (lemma98 S t w) w

include S t w c

def dependentInverse :
    Inverse B Γ (A.curried (outgoing A a) P) (fiberAt P (root a))
      (dependentEval a) (dependentYon c.proof.term (lemma98 S t w).term) :=
  Functions.throughIso c.family.uncurryIso (uncurried S t w c) w

def theorem95 : Witness B Γ ((A.curried (outgoing A a) P).isEquiv
    (fiberAt P (root a)) (dependentEval a)) :=
  (dependentInverse S t w c).equiv

def dependentYonEquiv : Witness B Γ ((fiberAt P (root a)).isEquiv
    (A.curried (outgoing A a) P) (dependentYon c.proof.term (lemma98 S t w).term)) :=
  (dependentInverse S t w c).flip.equiv

def connectionFormula (v : HasType B Γ u (fiberAt P (root a))) (r : Edge B Γ A a x f) :
    Path B Γ (fiberAt P (.pair x f))
      ((((dependentYon c.proof.term (lemma98 S t w).term).app u).app x).app f)
      (action c.proof.term (Connection.lift f) u) := by
  let T := lemma98 S t w
  let z := rootTyped t
  let l := InitialObject.extension c z T
  let h := InitialObject.sectionTyped c z T v
  let i := (l.composeAt c.family.curryMap v).trans
    ((c.family.curryMap.arrowCongr (InitialObject.extendBeta c z T v)).trans h.curryBeta)
  have b : HasType B Γ f ((outgoing A a).sub (TSub.one x)) := by rw [outgoing_inst]; exact r.arrow
  let k := i.curriedAt r.tgt b
  let y := Connection.tgt r
  let e := (h.curryAt r.tgt b).trans (InitialObject.sectionBeta c z T v y)
  let p := viaEdge z T y
  let d := Connection.edge r
  exact (k.trans e).toPath.concat (c.congr p d ((initialAt T y).join p.arrow d.arrow) v)

end Yoneda
end RSTT.Simplicial.Segal
