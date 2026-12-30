import Foundation.RSTT.Ordinary.Derived.Identity.Inverse
import Foundation.RSTT.Simplicial.Covariant.DiscreteProducts

/-! Ordinary function extensionality from the local weak scheme of RS 7.2.
Only the implication from pointwise paths to a path of functions is used. -/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m}
  {A D E : Ty sig n m} {x y z f g h a b c d u v i j k : Tm sig n m}
  {I : Cube sig} {K : Shape I} {p : Point sig (n+1)}
  {l : Nat} {Δ : Ctx sig n l} {σ : TSub sig n m l}
  {Y : Ty sig (n+1) m} {P : Ty sig n (m+1)} {s : Point sig n}

def WeakFunext.wk (w : WeakFunext B Γ) (_a : IsType B Γ A) : WeakFunext B (Γ.snoc A) :=
  ⟨fun i p => w.atFamily (aboveTrans (.next .here) i) p⟩

namespace Functions
def ext (w : WeakFunext B Γ) (s : HasType B Γ f (.pi A P)) (t : HasType B Γ g (.pi A P))
    (e : Path B (Γ.snoc A) P f.expand g.expand) :
    Path B Γ (.pi A P) f g := by
  let a := s.regular.out.openPi.1
  let b := s.expand
  let X := b.fromPoint
  let C := Derivation.sigmaF b.regular.out X
  let Z := Derivation.piF a C
  let c : Contr B (Γ.snoc A) (.sigma P (P.fromPoint f.expand)) := PathEnd.left.contractible b
  let U := (w.atFamily .here C).contractPi c
  have i : HasType B (Γ.snoc A) (.refl f.expand) ((P.fromPoint f.expand).sub (TSub.one f.expand)) := by
    rw [Ty.fromPoint_inst]
    exact .introId b
  have j : HasType B (Γ.snoc A) e.term ((P.fromPoint f.expand).sub (TSub.one g.expand)) := by
    rw [Ty.fromPoint_inst]
    exact e.typed
  let k := Derivation.pair b.regular.out X b i
  let l := Derivation.pair b.regular.out X t.expand j
  let q := U.join (.lam a k) (.lam a l)
  have z := Z.newest
  rw [Ty.sub, Ty.sub] at z
  have u := q.onBody (D := .pi A P) (d := .lam (.fst (Tm.var 0).expand)) (by
    rw [Ty.sub]
    exact .lam (a.wk Z) (.fst z.expand))
  simp only [Tm.sub, Tm.expand_sub] at u
  let left := (.trans (Derivation.fstEq k.expandLam) (Derivation.fstBeta b.regular.out X b i) :
    TmEq _ _ _ _ _)
  let right := (.trans (Derivation.fstEq l.expandLam) (Derivation.fstBeta b.regular.out X t.expand j) :
    TmEq _ _ _ _ _)
  exact u.changeEnds ((Derivation.lamEq a left).trans (.sym (.piEta s)))
    ((Derivation.lamEq a right).trans (.sym (.piEta t)))

def composePath (w : WeakFunext B Γ) (s : HasType B Γ f (A.arrow D))
    (t : HasType B Γ g (D.arrow A))
    (e : Path B (Γ.snoc A) (A.sub TSub.shift) ((g.sub TSub.shift).app f.expand) (.var 0)) :
    Path B Γ (A.arrow A) (.compose g f) .identity := by
  let a := s.regular.out.openPi.1
  let r := (t.wkArrow a).applyArrow s.expand
  exact ext w (s.composeArrow t) (.lam a a.newest)
    (e.changeEnds r.expandLam.sym a.newest.expandLam.sym)

/-- Pointwise section and retraction suffice. -/
def inverse (w : WeakFunext B Γ) (s : HasType B Γ f (A.arrow D))
    (t : HasType B Γ g (D.arrow A))
    (i : Path B (Γ.snoc A) (A.sub TSub.shift) ((g.sub TSub.shift).app f.expand) (.var 0))
    (j : Path B (Γ.snoc D) (D.sub TSub.shift) ((f.sub TSub.shift).app g.expand) (.var 0)) :
    Inverse B Γ A D f g := ⟨s, t, composePath w s t i, composePath w t s j⟩

end Functions
end RSTT.Simplicial.Segal
