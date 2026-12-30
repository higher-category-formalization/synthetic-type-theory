import Foundation.RSTT.Segal

/-!
# Open downstream tests of the Segal library

No Segal instance is assumed for the ground type. The carrier below
depends on an ordinary variable and the Segal structure is a fresh
hypothesis. Further tests use variable arrows, faces and composable paths.
-/
namespace Tests.Segal
open RSTT RSTT.Ordinary RSTT.Simplicial RSTT.Simplicial.Segal

def base : Base theory.bare 0 := ⟨CubeCtx.empty, []⟩
def ctx := (Ctx.nil (S := sig) (n := 0)).snoc .unit
def wf : WFContext base ctx := .snoc (.nil .nil) (.unitF (.nil .nil))
def carrier : Ty sig 0 1 := .path .unit (.var 0) (.var 0)
def formed : IsType base ctx carrier := .pathF (.unitF wf) (.var wf 0) (.var wf 0)

example : Witness base ctx ((isSegal carrier).arrow (restrictionEquiv carrier)) ×
    Witness base ctx ((restrictionEquiv carrier).arrow (isSegal carrier)) :=
  theorem55 formed

example : Witness base (ctx.snoc (isSegal carrier))
    (restrictionEquiv (carrier.sub TSub.shift)) := by
  let t := segalForm formed
  have c := t.newest
  rw [isSegal_sub] at c
  exact toRestriction (formed.wk t) c.witness

example : Witness base (ctx.snoc (restrictionEquiv carrier))
    (isSegal (carrier.sub TSub.shift)) := by
  let t := restrictionForm formed
  have c := t.newest
  rw [restrictionEquiv_sub] at c
  exact fromRestriction (formed.wk t) c.witness

variable {n m : Nat} {B : Base theory.bare n} {Γ : Ctx sig n m}
  {A : Ty sig n m} {x y z f g : Tm sig n m}

example (a : Edge B Γ A x y f) : TmEq B Γ (.eval f zero) x A :=
  a.start typedZero ⟨a.src.regular.ctx.wf, .refl typedZero⟩

example (a : Edge B Γ A x y f) : TmEq B Γ (.eval f one) y A :=
  a.finish typedOne ⟨a.src.regular.ctx.wf, .refl typedOne⟩

example (s : Witness B Γ (isSegal A)) (a : Edge B Γ A x y f) :
    Path B Γ (hom A x y) (specialize s a (idEdge a.tgt)).term.fst.fst f ×
    Path B Γ (hom A x y) (specialize s (idEdge a.src) a).term.fst.fst f :=
  ⟨leftUnit s a, rightUnit s a⟩

example (s : Witness B Γ (isSegal A)) (a : Edge B Γ A x y f) (b : Edge B Γ A y z g) :
    HasType B Γ (specialize s a b).term.fst.snd (hom₂ A f g (specialize s a b).term.fst.fst) :=
  compWitness (specialize s a b)

section
variable {X : Ty sig n m} {Y : Ty sig n (m+1)}
  {I : Cube sig} {K : Shape I} {F : Ty sig (n+1) m}

example (y : IsType B (Γ.snoc X) Y) (s : Witness B (Γ.snoc X) (isSegal Y))
    (ax : Witness B (Γ.snoc (.diagram horn₂₁ (.pi X Y))) (piPremise X Y)) :
    Witness B Γ (isSegal (.pi X Y)) := segalPi y s ax

example (w : WFContext B Γ) (y : IsType (B.over K) (Γ.ps .weaken) F)
    (ax : Relative.Funext B Γ (.empty I) K) :
    Witness B Γ ((Ty.shapePi K (isSegal F)).arrow (isSegal (.shapePi K F))) :=
  theorem56Shape w y ax

example (u : Edge B Γ A x y f) :
    TmEq B Γ (.app (triangleMap A x y (identity x) f f (secondDegeneracy f) f)
      (.refl f)) (secondDegeneracy f) (hom₂ A (identity x) f f) :=
  triangleMapBeta (idEdge u.src) u u (rightTriangle u)

example {s h a : Tm sig n m} (c : HasType B Γ s (isSegal A)) (u : Edge B Γ A x y f)
    (v : Edge B Γ A y z g) (r : Edge B Γ A x z h) (p : HasType B Γ a (hom₂ A f g h)) :
    Path B Γ (hom A x z) (comp s x y z f g) h :=
  (readCell c u v r p).1

end

section
variable {w h c : Tm sig n m} (q : HasType B Γ c (isSegal A))
  (i : Edge B Γ A x y f) (j : Edge B Γ A y z g) (r : Edge B Γ A z w h)
include q i j r

example : Path B Γ (hom A x w) (comp c x y w f (comp c y z w g h))
    (comp c x z w (comp c x y z f g) h) :=
  associativity q i j r

example : HasType B Γ
    (tetra c f g h (cell c x y z f g) (cell c y z w g h)) (.diagram (simplex 3) A) :=
  (canonicalTriple q i j r).tetraTyped

example {s t : Point sig n} (ts : Deriv theory B.cube B.faces (le t s)) :
    TmEq B Γ (.eval (tetra c f g h (cell c x y z f g) (cell c y z w g h))
      (PrismRetract.triple s t t))
      (.eval (lowerFace c f g h (cell c x y z f g) (cell c y z w g h)) (.pair s t)) A :=
  (canonicalTriple q i j r).face2 ts

end

section
variable {c f' f'' g' g'' p p' q q' : Tm sig n m}
  (d : Composition B Γ A x y z c)
  (u : HasType B Γ p (.path (hom A x y) f f'))
  (u' : HasType B Γ p' (.path (hom A x y) f' f''))
  (v : HasType B Γ q (.path (hom A y z) g g'))
  (v' : HasType B Γ q' (.path (hom A y z) g' g''))
include d u v

example : HasType B Γ (horizontal A c x y z f f' g g' p q)
    (.path (hom A x z) (comp c x y z f g) (comp c x y z f' g')) :=
  d.horizontalTyped u v

example : Path B Γ (.path (hom A x z) (comp c x y z f g) (comp c x y z f' g))
    (horizontal A c x y z f f' g g p (.refl g))
    (.ap (hom A x y) (hom A x z) (post c x y z g) f f' p) :=
  d.whiskerLeft u v.regular.out.openPath.2.1

example : Path B Γ (.path (hom A x z) (comp c x y z f g) (comp c x y z f g'))
    (horizontal A c x y z f f g g' (.refl f) q)
    (.ap (hom A y z) (hom A x z) (pre c x y z f) g g' q) :=
  d.whiskerRight u.regular.out.openPath.2.1 v

include u' v' in
example : Path B Γ (.path (hom A x z) (comp c x y z f g) (comp c x y z f'' g''))
    (horizontal A c x y z f f'' g g'' (.concat (hom A x y) f f' f'' p p')
      (.concat (hom A y z) g g' g'' q q'))
    (.concat (hom A x z) (comp c x y z f g) (comp c x y z f' g') (comp c x y z f'' g'')
      (horizontal A c x y z f f' g g' p q) (horizontal A c x y z f' f'' g' g'' p' q')) :=
  d.interchange u u' v v'

end

end Tests.Segal
