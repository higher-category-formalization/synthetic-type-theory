import Foundation.RSTT.Simplicial.Segal.Homotopies
import Foundation.RSTT.Ordinary.Derived.Identity.Concatenation

/-!
# Composition and whiskering

Postcomposition and precomposition are object functions. Their
β equations convert ap to paths between the selected composites.
-/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D : Ty sig n m} {x y z w f g h k a b c d : Tm sig n m} {σ : TSub sig n m l}
variable {p q p' q' i j f' g' : Tm sig n m}

structure Composition (B : Base (Language.mk theory decls) n) (Γ : Ctx sig n m) (A : Ty sig n m)
    (x y z c : Tm sig n m) where
  src : HasType B Γ x A
  mid : HasType B Γ y A
  tgt : HasType B Γ z A
  segal : HasType B Γ c (isSegal A)

def composition (s : HasType B Γ c (isSegal A))
    (u : Edge B Γ A x y f) (v : Edge B Γ A y z g) : Composition B Γ A x y z c :=
  ⟨u.src, u.tgt, v.tgt, s⟩

def post (c x y z g : Tm sig n m) : Tm sig n m :=
  .lam (comp (c.sub TSub.shift) (x.sub TSub.shift) (y.sub TSub.shift)
    (z.sub TSub.shift) (.var 0) (g.sub TSub.shift))

def pre (c x y z f : Tm sig n m) : Tm sig n m :=
  .lam (comp (c.sub TSub.shift) (x.sub TSub.shift) (y.sub TSub.shift)
    (z.sub TSub.shift) (f.sub TSub.shift) (.var 0))

theorem comp_sub (c x y z f g : Tm sig n m) (σ : TSub sig n m l) :
    (comp c x y z f g).sub σ =
    comp (c.sub σ) (x.sub σ) (y.sub σ) (z.sub σ) (f.sub σ) (g.sub σ) := rfl

theorem post_sub (c x y z g : Tm sig n m) (σ : TSub sig n m l) :
    (post c x y z g).sub σ =
    post (c.sub σ) (x.sub σ) (y.sub σ) (z.sub σ) (g.sub σ) := by
  simp only [post, Tm.sub, comp_sub, Tm.shift_sub]
  rfl

theorem pre_sub (c x y z f : Tm sig n m) (σ : TSub sig n m l) :
    (pre c x y z f).sub σ =
    pre (c.sub σ) (x.sub σ) (y.sub σ) (z.sub σ) (f.sub σ) := by
  simp only [pre, Tm.sub, comp_sub, Tm.shift_sub]
  rfl

namespace Composition
variable (d : Composition B Γ A x y z c)
include d

def subst (s : TypedSubst B Γ Δ σ) :
    Composition B Δ (A.sub σ) (x.sub σ) (y.sub σ) (z.sub σ) (c.sub σ) :=
  ⟨d.src.replace s, d.mid.replace s, d.tgt.replace s, by
    rw [← isSegal_sub]
    exact d.segal.replace s⟩

def apply (u : HasType B Γ f (hom A x y)) (v : HasType B Γ g (hom A y z)) :
    HasType B Γ (comp c x y z f g) (hom A x z) :=
  (composeEdge d.segal ⟨d.src, d.mid, u⟩ ⟨d.mid, d.tgt, v⟩).arrow

def postBody (v : HasType B Γ g (hom A y z)) :
    HasType B (Γ.snoc (hom A x y))
      (comp (c.sub TSub.shift) (x.sub TSub.shift) (y.sub TSub.shift)
        (z.sub TSub.shift) (.var 0) (g.sub TSub.shift)) ((hom A x z).sub TSub.shift) := by
  let t := homForm d.src d.mid
  rw [hom_sub]
  exact (d.subst (.shift t.extend)).apply
    (by rw [← hom_sub]; exact t.newest) (by rw [← hom_sub]; exact v.wk t)

def preBody (u : HasType B Γ f (hom A x y)) :
    HasType B (Γ.snoc (hom A y z))
      (comp (c.sub TSub.shift) (x.sub TSub.shift) (y.sub TSub.shift)
        (z.sub TSub.shift) (f.sub TSub.shift) (.var 0)) ((hom A x z).sub TSub.shift) := by
  let t := homForm d.mid d.tgt
  rw [hom_sub]
  exact (d.subst (.shift t.extend)).apply
    (by rw [← hom_sub]; exact u.wk t) (by rw [← hom_sub]; exact t.newest)

def postTyped (v : HasType B Γ g (hom A y z)) :
    HasType B Γ (post c x y z g) ((hom A x y).arrow (hom A x z)) :=
  .lam (homForm d.src d.mid) (d.postBody v)

def preTyped (u : HasType B Γ f (hom A x y)) :
    HasType B Γ (pre c x y z f) ((hom A y z).arrow (hom A x z)) :=
  .lam (homForm d.mid d.tgt) (d.preBody u)

def postBeta (u : HasType B Γ f (hom A x y)) (v : HasType B Γ g (hom A y z)) :
    TmEq B Γ (.app (post c x y z g) f) (comp c x y z f g) (hom A x z) := by
  have t := Derivation.piBeta (homForm d.src d.mid) (d.postBody v) u
  simp only [Ty.drop_inst, comp_sub, Tm.drop_inst] at t
  exact t

def preBeta (u : HasType B Γ f (hom A x y)) (v : HasType B Γ g (hom A y z)) :
    TmEq B Γ (.app (pre c x y z f) g) (comp c x y z f g) (hom A x z) := by
  have t := Derivation.piBeta (homForm d.mid d.tgt) (d.preBody u) v
  simp only [Ty.drop_inst, comp_sub, Tm.drop_inst] at t
  exact t

def postPaths (u : HasType B Γ f (hom A x y)) (u' : HasType B Γ f' (hom A x y))
    (v : HasType B Γ g (hom A y z)) :
    TyEq B Γ (.path (hom A x z) (.app (post c x y z g) f) (.app (post c x y z g) f'))
      (.path (hom A x z) (comp c x y z f g) (comp c x y z f' g)) :=
  .pathEq (.tyRefl (homForm d.src d.tgt)) (d.postBeta u v) (d.postBeta u' v)

def prePaths (u : HasType B Γ f (hom A x y)) (v : HasType B Γ g (hom A y z))
    (v' : HasType B Γ g' (hom A y z)) :
    TyEq B Γ (.path (hom A x z) (.app (pre c x y z f) g) (.app (pre c x y z f) g'))
      (.path (hom A x z) (comp c x y z f g) (comp c x y z f g')) :=
  .pathEq (.tyRefl (homForm d.src d.tgt)) (d.preBeta u v) (d.preBeta u v')


def postAp (e : HasType B Γ p (.path (hom A x y) f f')) (v : HasType B Γ g (hom A y z)) :
    HasType B Γ (.ap (hom A x y) (hom A x z) (post c x y z g) f f' p)
      (.path (hom A x z) (comp c x y z f g) (comp c x y z f' g)) :=
  let l := e.regular.out.openPath.2
  .conv ((d.postTyped v).ap e) (d.postPaths l.1 l.2 v)

def preAp (u : HasType B Γ f (hom A x y)) (e : HasType B Γ q (.path (hom A y z) g g')) :
    HasType B Γ (.ap (hom A y z) (hom A x z) (pre c x y z f) g g' q)
      (.path (hom A x z) (comp c x y z f g) (comp c x y z f g')) :=
  let l := e.regular.out.openPath.2
  .conv ((d.preTyped u).ap e) (d.prePaths u l.1 l.2)

def postRefl (u : HasType B Γ f (hom A x y)) (v : HasType B Γ g (hom A y z)) :
    TmEq B Γ (.ap (hom A x y) (hom A x z) (post c x y z g) f f (.refl f))
      (.refl (comp c x y z f g)) (.path (hom A x z) (comp c x y z f g) (comp c x y z f g)) :=
  let e := d.postPaths u u v
  ((d.postTyped v).apBeta u).eqConv e |>.trans ((Derivation.reflEq (d.postBeta u v)).eqConv e)

def preRefl (u : HasType B Γ f (hom A x y)) (v : HasType B Γ g (hom A y z)) :
    TmEq B Γ (.ap (hom A y z) (hom A x z) (pre c x y z f) g g (.refl g))
      (.refl (comp c x y z f g)) (.path (hom A x z) (comp c x y z f g) (comp c x y z f g)) :=
  let e := d.prePaths u v v
  ((d.preTyped u).apBeta v).eqConv e |>.trans ((Derivation.reflEq (d.preBeta u v)).eqConv e)

end Composition
end RSTT.Simplicial.Segal
