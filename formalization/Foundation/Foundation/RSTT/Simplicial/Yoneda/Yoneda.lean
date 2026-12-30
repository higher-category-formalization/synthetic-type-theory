import Foundation.RSTT.Simplicial.Yoneda.InitialFiber
import Foundation.RSTT.Simplicial.Yoneda.YonedaMaps

/-! RS 9.1, 9.3 and 9.4. The usual proof by naturality and the right unit. -/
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

def weakenMap (j : HasType B Γ g (maps A a P)) (t : IsType B Γ D) :
    HasType B (Γ.snoc D) (g.sub TSub.shift)
      (maps (A.sub TSub.shift) (a.sub TSub.shift) (P.sub (TSub.lift TSub.shift))) := by
  rw [← maps_sub]; exact j.wk t

def wkSegal (s : Witness B Γ (isSegal A)) (r : IsType B Γ D) :
    Witness B (Γ.snoc D) (isSegal (A.sub TSub.shift)) :=
  ⟨s.term.sub TSub.shift, by rw [← isSegal_sub]; exact s.typed.wk r⟩

def atObject (c : Covariant B Γ A P) (S : Witness B Γ (isSegal A))
    (t : HasType B Γ a A) (j : HasType B Γ g (maps A a P))
    (s : HasType B Γ x A) (w : WeakFunext B Γ) :
    Path B Γ ((hom A a x).arrow (fiberAt P x)) (transportMap c.proof.term (atId a g)) (g.app x) := by
  let h := homForm t s
  let u := value t j
  let p := componentPath (c.wk h) (t.wk h) (wkSegal S h) (weakenMap j h) (generic t s)
  have q := p
  rw [← atId_sub, fiberAt, ← Ty.inst_sub] at q
  apply Functions.ext w (actionTyped c t u s) (mapAt j s)
  exact q.changeEnds (actionBeta c t u s).sym (.refl (mapAt j s).expand)

def recoverSend (c : Covariant B Γ A P) (S : Witness B Γ (isSegal A)) (t : HasType B Γ a A)
    (j : HasType B Γ g (maps A a P)) (w : WeakFunext B Γ) :
    Path B Γ (maps A a P) (send c.proof.term (atId a g)) g := by
  let h := t.regular.out
  have k := atObject (c.wk h) (wkSegal S h) (t.wk h) (weakenMap j h) h.newest (w.wk h)
  rw [fiberAt, Ty.reopen, ← atId_sub] at k
  exact Functions.ext w (sendTyped c t (value t j)) j
    (k.changeEnds (sendBody c t (value t j)).expandLam.sym (.refl j.expand))

def recover (c : Covariant B Γ A P) (S : Witness B Γ (isSegal A)) (t : HasType B Γ a A)
    (j : HasType B Γ g (maps A a P)) (w : WeakFunext B Γ) :
    Path B Γ (maps A a P) ((yon c.proof.term).app ((evid a).app g)) g :=
  let e := ((yonTyped c t).arrowCongr (evalBeta c.family t j)).trans (yonBeta c t (value t j))
  e.toPath.concat (recoverSend c S t j w)

/-- Both inverse paths are paths of functions in the object theory. -/
def theorem91 (c : Covariant B Γ A P) (S : Witness B Γ (isSegal A))
    (t : HasType B Γ a A) (w : WeakFunext B Γ) :
    Inverse B Γ (maps A a P) (fiberAt P a) (evid a) (yon c.proof.term) := by
  let i := form c.family t
  let j := c.family.instantiate t.regular.ctx t
  have u := i.newest
  have v := j.newest
  rw [maps_sub] at u
  rw [Ty.inst_sub] at v
  apply Functions.inverse w (evaluation c.family t) (yonTyped c t)
  · rw [Tm.expand, yon_sub, evid_sub, maps_sub]
    exact recover (c.wk i) (wkSegal S i) (t.wk i) u (w.wk i)
  · rw [Tm.expand, yon_sub, evid_sub, fiberAt, Ty.inst_sub]
    exact compute (c.wk j) (t.wk j) v

def evaluationEquiv (c : Covariant B Γ A P) (S : Witness B Γ (isSegal A))
    (t : HasType B Γ a A) (w : WeakFunext B Γ) :
    Witness B Γ ((maps A a P).isEquiv (fiberAt P a) (evid a)) :=
  (theorem91 c S t w).equiv

def yonEquiv (c : Covariant B Γ A P) (S : Witness B Γ (isSegal A))
    (t : HasType B Γ a A) (w : WeakFunext B Γ) :
    Witness B Γ ((fiberAt P a).isEquiv (maps A a P) (yon c.proof.term)) :=
  (theorem91 c S t w).flip.equiv

/-- The covariant embedding sends b → a to precomposition on outgoing arrows. -/
def embedding (S : Witness B Γ (isSegal A)) (t : HasType B Γ a A) (r : HasType B Γ b A)
    (w : WeakFunext B Γ) :
    Witness B Γ ((hom A b a).isEquiv (maps A a (outgoing A b))
      (yon (Representable.covariant S r).proof.term)) := by
  rw [← outgoing_inst]
  exact yonEquiv (Representable.covariant S r) S t w

def precompose (S : Witness B Γ (isSegal A)) (t : HasType B Γ a A) (r : HasType B Γ b A)
    (j : HasType B Γ g (maps A a (outgoing A b))) (e : Edge B Γ A a x f) :
    Path B Γ (hom A b x) ((g.app x).app f)
      (comp S.term b a x (atId a g) f) := by
  let c := Representable.covariant S r
  have l := componentPath c t S j e
  rw [fiberAt, outgoing_inst] at l
  have u : HasType B Γ (atId a g) (hom A b a) := by
    rw [← outgoing_inst]
    exact value t j
  have k := Representable.transport S c ⟨r,t,u⟩ e
  change Path _ _ _ _ (comp S.term b a x (atId a g) f) at k
  exact l.reverse.concat k

end Yoneda
end RSTT.Simplicial.Segal
