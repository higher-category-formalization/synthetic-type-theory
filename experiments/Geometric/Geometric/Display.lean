import Geometric.Recognize

/-!
# Relative filling on all horn weights

When the restrictions for the total space and base have strict
inverses, the display representing the extension has one as well.
The resulting section has both the prescribed boundary and the given
projection. In particular this applies to any ordinary functor.
-/
namespace RSTT.Simplicial.Transfer.Geometric.Relative
open Double Families Families.Extension
universe u v w r s t
variable {K : Double.{u}} {L : Double.{v}} {E : Double.{w}} {P : Double.{r}}
  {W : Double.{s}} {V : Double.{t}} {i : Hom K L}
  (e : Inverse (restrict i E)) (x : Inverse (restrict i P)) (p : Hom E P)

/-- The chosen lift is the extension in E. Uniqueness in P fixes its projection. -/
def inverse : Inverse (display i p) where
  inv := e.inv.comp (Sec.var (postAt K p) (restrict i P)).map
  left := e.left
  right := by
    apply Hom.ext
    intro m n z
    apply Subtype.ext
    have h : (postAt L p).app (e.inv.app z.val.2) = x.inv.app ((postAt K p).app z.val.2) :=
      Hom.at (inverseSquare e x (postAt L p) (postAt K p) rfl) _
    exact Prod.ext (h.trans ((congrArg x.inv.app z.property).trans (Hom.at x.left _)))
      (Hom.at e.right _)

variable {p} {a : Hom (prod W L) P} {b : Sec p (a.comp (base W i))}

def extend (b : Sec p (a.comp (base W i))) : Term b :=
  ⟨(inverse e x p).inv.comp (name b), Hom.ext fun z => Hom.at (inverse e x p).right ((name b).app z)⟩

theorem over_base (b : Sec p (a.comp (base W i))) :
    p.comp (uncurry (extend e x b).map) = a := ((classify _).mp (extend e x b).lies).1

theorem over_rim (b : Sec p (a.comp (base W i))) :
    (uncurry (extend e x b).map).comp (base W i) = b.map :=
  ((classify _).mp (extend e x b).lies).2

theorem unique (t : Term b) : extend e x b = t :=
  Sec.ext (Hom.ext fun z => (congrArg (inverse e x p).inv.app (Hom.at t.lies z).symm).trans
    (Hom.at (inverse e x p).left _))

theorem natural (b : Sec p (a.comp (base W i))) (f : Hom V W) :
    extend e x (a := a.comp (over f _)) (b.pull (over f _)) = reindex (extend e x b) f :=
  unique e x _

variable {d : Nat} (j : Fin (d+1)) (lo : 0 < j.val) (hi : j.val < d)

/-- This is an isomorphism of displays, stronger than a section for each
individual boundary. -/
def all (e : Inverse (rs55 E)) (x : Inverse (rs55 P)) (p : Hom E P) :
    Inverse (display (embed (hornInSimplex d j)) p) :=
  inverse (allHorns j lo hi e) (allHorns j lo hi x) p

variable {C : Cat.{u,v}} {D : Cat.{w,r}}

def onFunctor (F : Nerves.Functor C D) :
    Inverse (display (embed (hornInSimplex d j)) F.onNerve) :=
  all j lo hi C.rs55Inverse D.rs55Inverse F.onNerve

end RSTT.Simplicial.Transfer.Geometric.Relative
