import Foundation.RSTT.Ordinary.Derived.Identity.FiberSection
import Foundation.RSTT.Ordinary.Derived.Identity.ContractibleElim

/-!
# Equivalences between families with contractible total spaces

A constructive version of the total-space argument needed in RS 4.8.
For X,Y over A and f : Π a, X(a) → Y(a), assume both totals are
contractible. Choose (a,x) in the first total. Over (a,f a x) the
canonical element of the fiber is (x,refl). Extend it over the second
total, retaining its propositional computation. Extend that computation
over the first total. The fiber-section criterion applies pointwise.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S} {n m l : Nat}
  {B : Base T n} {Γ : Ctx S n m} {Θ : Ctx S n l}
  {A D E : Ty S n m} {P : Ty S n (m+1)} {C : Ty S n (m+2)}
  {a b c d p q f : Tm S n m}

variable {X Y : Ty S n (m+1)} {g : Tm S n (m+1)}

theorem Ty.two (C : Ty S n (m+2)) (a b : Tm S n m) :
    C.sub (TSub.two a b) = (C.sub (TSub.lift (TSub.one a))).sub (TSub.one b) :=
  (Ty.atPath_two C a b).symm

theorem Tm.two (d : Tm S n (m+2)) (a b : Tm S n m) :
    d.sub (TSub.two a b) = (d.sub (TSub.lift (TSub.one a))).sub (TSub.one b) := by
  rw [sub_comp, TSub.lift_one_arg]
  rfl

namespace Total

def sections (v : Contr B Γ (.sigma A Y)) (g₀ : HasType B (Γ.snoc A) g (X.arrow Y))
    (r : HasType B Γ a A) (x : HasType B Γ b (X.sub (TSub.one a))) :
    Σ s : Witness B ((Γ.snoc A).snoc Y) (X.fibers Y g),
      Witness B Γ ((X.atImage Y g s.term).sub (TSub.two a b)) := by
  let H := v.center.regular.out.openSigma.2
  have Z : IsType B ((Γ.snoc A).snoc Y) (X.fibers Y g) :=
    (g₀.wkArrow H).fiber H.newest
  have k := g₀.replace (.one r.regular.ctx r)
  simp only [Judgment.sub, Ty.arrow_sub] at k
  let y := k.applyArrow x
  have t := k.fiberPair x (.introId y)
  obtain ⟨s, e⟩ := Contractible.extendPair v Z r y (d := .pair b (.refl (.app (g.sub (TSub.one a)) b)))
    (by rw [Ty.two, Ty.fibers_sub, Ty.fibers_inst]; exact t)
  refine ⟨s, ?_⟩
  rw [Ty.two, Ty.fibers_sub, Ty.fibers_inst, Tm.two] at e
  rw [Ty.two, Ty.atImage_sub, Ty.atImage_inst]
  exact e

/-- The general contractible-totals criterion in the extended context. -/
def fiberwise (u : Contr B Γ (.sigma A X)) (v : Contr B Γ (.sigma A Y))
    (h : HasType B (Γ.snoc A) g (X.arrow Y)) :
    Witness B (Γ.snoc A) (X.isEquiv Y g) :=
  let r := Derivation.fst u.center
  let x := Derivation.snd u.center
  let s := sections v h r x
  let w := FiberSection.mk h s.1.typed
  let beta := Contractible.extendPair u w.atImage r x s.2.typed
  w.equivalence beta.1

def equivAt (u : Contr B Γ (.sigma A X)) (v : Contr B Γ (.sigma A Y))
    (h : HasType B (Γ.snoc A) g (X.arrow Y)) (r : HasType B Γ a A) :
    Witness B Γ ((X.sub (TSub.one a)).isEquiv (Y.sub (TSub.one a)) (g.sub (TSub.one a))) := by
  rw [← Ty.isEquiv_sub]
  exact (fiberwise u v h).inst r

/-- Fundamental lemma for a family with contractible total space.
The map is transport from the given element, with no extra β assumption. -/
def pathMapEquiv (v : Contr B Γ (.sigma A P)) (x : HasType B Γ a A)
    (z : HasType B Γ d (P.sub (TSub.one a))) (y : HasType B Γ b A) :
    Witness B Γ ((Ty.path A a b).isEquiv (P.sub (TSub.one b)) (.pathMap A a P d b)) := by
  let h := v.center.regular.out.openSigma.2
  let u : Contr B Γ (.sigma A (A.fromPoint a)) := PathEnd.left.contractible x
  have r := Derivation.idElim (d := d) (x.jType (h.wk x.fromPoint)) x
    (by rw [Ty.atPath_drop]; exact z)
  have g : HasType B (Γ.snoc A) (Tm.j (A.jType a (P.sub TSub.shift)) d).expand
      ((A.fromPoint a).arrow P) := r.expand
  have t := equivAt u v g y
  rw [Ty.fromPoint_inst, Tm.expand_inst] at t
  exact t

end Total

end RSTT.Ordinary
