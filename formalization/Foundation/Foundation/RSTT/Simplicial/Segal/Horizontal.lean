import Foundation.RSTT.Simplicial.Segal.Whiskering

/-!
# RS 5.13–5.14

Horizontal composition first moves the first input by postcomposition
and then the second input by precomposition. This definition by two
applications of J and path concatenation computes at two reflexivities.
-/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D : Ty sig n m} {x y z w f g h k a b c d : Tm sig n m} {σ : TSub sig n m l}
variable {p q p' q' i j f' g' : Tm sig n m}

def horizontal (A : Ty sig n m) (c x y z f f' g g' p q : Tm sig n m) : Tm sig n m :=
  .concat (hom A x z) (comp c x y z f g) (comp c x y z f' g) (comp c x y z f' g')
    (.ap (hom A x y) (hom A x z) (post c x y z g) f f' p)
    (.ap (hom A y z) (hom A x z) (pre c x y z f') g g' q)

theorem horizontal_sub (A : Ty sig n m) (c x y z f f' g g' p q : Tm sig n m)
    (σ : TSub sig n m l) :
    (horizontal A c x y z f f' g g' p q).sub σ =
    horizontal (A.sub σ) (c.sub σ) (x.sub σ) (y.sub σ) (z.sub σ) (f.sub σ) (f'.sub σ)
      (g.sub σ) (g'.sub σ) (p.sub σ) (q.sub σ) := by
  simp only [horizontal, Tm.concat_sub, Tm.ap_sub, hom_sub, comp_sub, post_sub, pre_sub]

namespace Composition
variable (d : Composition B Γ A x y z c)
include d

/-- 5.13. Arguments are in diagram order p, q. The output represents q ◦₂ p. -/
def horizontalTyped (u : HasType B Γ p (.path (hom A x y) f f'))
    (v : HasType B Γ q (.path (hom A y z) g g')) :
    HasType B Γ (horizontal A c x y z f f' g g' p q)
      (.path (hom A x z) (comp c x y z f g) (comp c x y z f' g')) :=
  (d.postAp u v.regular.out.openPath.2.1).concat (d.preAp u.regular.out.openPath.2.2 v)

def horizontalCongr (u : TmEq B Γ p i (.path (hom A x y) f f'))
    (v : TmEq B Γ q j (.path (hom A y z) g g')) :
    TmEq B Γ (horizontal A c x y z f f' g g' p q) (horizontal A c x y z f f' g g' i j)
      (.path (hom A x z) (comp c x y z f g) (comp c x y z f' g')) :=
  let a := u.regular.out.1.openPath.2
  let b := v.regular.out.1.openPath.2
  .concatCongr (((d.postTyped b.1).apCongr u).eqConv (d.postPaths a.1 a.2 b.1))
    (((d.preTyped a.2).apCongr v).eqConv (d.prePaths a.2 b.1 b.2))

/-- With a reflexivity in the second input, the equation is judgmental. -/
def postCompute (u : HasType B Γ p (.path (hom A x y) f f')) (v : HasType B Γ g (hom A y z)) :
    TmEq B Γ (horizontal A c x y z f f' g g p (.refl g))
      (.ap (hom A x y) (hom A x z) (post c x y z g) f f' p)
      (.path (hom A x z) (comp c x y z f g) (comp c x y z f' g)) :=
  let e := d.postAp u v
  (Derivation.concatCongr (.refl e) (d.preRefl u.regular.out.openPath.2.2 v)).trans e.concatBeta

def horizontalBeta (u : HasType B Γ f (hom A x y)) (v : HasType B Γ g (hom A y z)) :
    TmEq B Γ (horizontal A c x y z f f g g (.refl f) (.refl g))
      (.refl (comp c x y z f g)) (.path (hom A x z) (comp c x y z f g) (comp c x y z f g)) :=
  (d.postCompute (.introId u) v).trans (d.postRefl u v)

/-- 5.14, whiskering by g on the left. -/
def whiskerLeft (u : HasType B Γ p (.path (hom A x y) f f')) (v : HasType B Γ g (hom A y z)) :
    Path B Γ (.path (hom A x z) (comp c x y z f g) (comp c x y z f' g))
      (horizontal A c x y z f f' g g p (.refl g))
      (.ap (hom A x y) (hom A x z) (post c x y z g) f f' p) :=
  (d.postCompute u v).toPath

/-- 5.14, whiskering by f on the right. The left unit of concatenation
is propositional, hence one more path induction. -/
def whiskerRight (u : HasType B Γ f (hom A x y)) (v : HasType B Γ q (.path (hom A y z) g g')) :
    Path B Γ (.path (hom A x z) (comp c x y z f g) (comp c x y z f g'))
      (horizontal A c x y z f f g g' (.refl f) q)
      (.ap (hom A y z) (hom A x z) (pre c x y z f) g g' q) :=
  let a := d.preAp u v
  let e := Derivation.concatCongr (d.postRefl u v.regular.out.openPath.2.1) (.refl a)
  e.toPath.concat a.concatLeft

end Composition
end RSTT.Simplicial.Segal
