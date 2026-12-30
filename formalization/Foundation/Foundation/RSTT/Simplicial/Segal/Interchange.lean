import Foundation.RSTT.Simplicial.Segal.Horizontal

/-!
# Middle-four interchange (RS 5.15)

Take paths in traversal order. First compare the two terms when
both second steps are reflexivities. The first steps remain arbitrary.
Path induction twice then gives the full square.
-/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D : Ty sig n m} {x y z w f g h k a b c d : Tm sig n m} {σ : TSub sig n m l}
variable {p q p' q' i j f' g' : Tm sig n m}
variable {f'' g'' : Tm sig n m}

def interchangeType (A : Ty sig n m) (c x y z f f' f'' g g' g'' p p' q q' : Tm sig n m) :
    Ty sig n m :=
  .path (.path (hom A x z) (comp c x y z f g) (comp c x y z f'' g''))
    (horizontal A c x y z f f'' g g'' (.concat (hom A x y) f f' f'' p p')
      (.concat (hom A y z) g g' g'' q q'))
    (.concat (hom A x z) (comp c x y z f g) (comp c x y z f' g') (comp c x y z f'' g'')
      (horizontal A c x y z f f' g g' p q) (horizontal A c x y z f' f'' g' g'' p' q'))

theorem interchangeType_sub (A : Ty sig n m) (c x y z f f' f'' g g' g'' p p' q q' : Tm sig n m)
    (σ : TSub sig n m l) :
    (interchangeType A c x y z f f' f'' g g' g'' p p' q q').sub σ =
    interchangeType (A.sub σ) (c.sub σ) (x.sub σ) (y.sub σ) (z.sub σ)
      (f.sub σ) (f'.sub σ) (f''.sub σ) (g.sub σ) (g'.sub σ) (g''.sub σ)
      (p.sub σ) (p'.sub σ) (q.sub σ) (q'.sub σ) := by
  simp only [interchangeType, Ty.sub, Tm.concat_sub, horizontal_sub, hom_sub, comp_sub]

namespace Composition
variable (d : Composition B Γ A x y z c)
include d

def interchangeForm (u : HasType B Γ p (.path (hom A x y) f f'))
    (u' : HasType B Γ p' (.path (hom A x y) f' f''))
    (v : HasType B Γ q (.path (hom A y z) g g'))
    (v' : HasType B Γ q' (.path (hom A y z) g' g'')) :
    IsType B Γ (interchangeType A c x y z f f' f'' g g' g'' p p' q q') :=
  let k := d.horizontalTyped (u.concat u') (v.concat v')
  .pathF k.regular.out k ((d.horizontalTyped u v).concat (d.horizontalTyped u' v'))

def interchangeBase (u : HasType B Γ p (.path (hom A x y) f f'))
    (v : HasType B Γ q (.path (hom A y z) g g')) :
    Witness B Γ (interchangeType A c x y z f f' f' g g' g' p (.refl f') q (.refl g')) :=
  let h := d.horizontalTyped u v
  let e := d.horizontalBeta u.regular.out.openPath.2.2 v.regular.out.openPath.2.2
  let r := (Derivation.concatCongr (.refl h) e).trans h.concatBeta
  ((d.horizontalCongr u.concatBeta v.concatBeta).trans r.sym).toPath

omit d in
def pullPath (t : TypedSubst B Γ Δ σ) (u : HasType B Γ p (.path (hom A x y) f f')) :
    HasType B Δ (p.sub σ)
      (.path (hom (A.sub σ) (x.sub σ) (y.sub σ)) (f.sub σ) (f'.sub σ)) := by
  rw [← hom_sub]
  exact u.replace t

def interchangeOne (u : HasType B Γ p (.path (hom A x y) f f'))
    (u' : HasType B Γ p' (.path (hom A x y) f' f''))
    (v : HasType B Γ q (.path (hom A y z) g g')) :
    Witness B Γ (interchangeType A c x y z f f' f'' g g' g' p p' q (.refl g')) := by
  let r := u.regular.out.openPath.2.2
  have e := r.genericPath
  rw [hom_sub] at e
  let w := e.regular.ctx
  let t : TypedSubst B Γ _ TSub.dropTwo := (TypedSubst.shift w.openCtx.1).comp (.shift w)
  let a := pullPath t v
  let M := (d.subst t).interchangeForm (pullPath t u) e a (.introId a.regular.out.openPath.2.2)
  have k := Witness.inductPath M (by
    simp only [interchangeType_sub, Tm.sub, Ty.drop_two, Tm.drop_two]
    exact d.interchangeBase u v) u'
  simp only [interchangeType_sub, Tm.sub, Ty.drop_two, Tm.drop_two] at k
  exact k

/-- RS 5.15. Horizontal after vertical composition agrees by a
higher path with vertical after horizontal composition. -/
def interchange (u : HasType B Γ p (.path (hom A x y) f f'))
    (u' : HasType B Γ p' (.path (hom A x y) f' f''))
    (v : HasType B Γ q (.path (hom A y z) g g'))
    (v' : HasType B Γ q' (.path (hom A y z) g' g'')) :
    Witness B Γ (interchangeType A c x y z f f' f'' g g' g'' p p' q q') := by
  let r := v.regular.out.openPath.2.2
  have e := r.genericPath
  rw [hom_sub] at e
  let w := e.regular.ctx
  let t : TypedSubst B Γ _ TSub.dropTwo := (TypedSubst.shift w.openCtx.1).comp (.shift w)
  let M := (d.subst t).interchangeForm (pullPath t u) (pullPath t u') (pullPath t v) e
  have k := Witness.inductPath M (by
    simp only [interchangeType_sub, Tm.sub, Ty.drop_two, Tm.drop_two]
    exact d.interchangeOne u u' v) v'
  simp only [interchangeType_sub, Tm.sub, Ty.drop_two, Tm.drop_two] at k
  exact k

end Composition
end RSTT.Simplicial.Segal
