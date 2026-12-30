import FamilyTransfer.Lifts.Cone

/-!
# The total space of a strict covariant display (RS 8.8)

Extend over a given triangle using its initial vertex. Two arrows of
the horn determine the boundary, so uniqueness on the interval suffices
to recover the supplied partial lift. The strict Segal condition first
enters when choosing the base triangle.
-/
namespace RSTT.Simplicial.Families.Covariant
open Transfer Transfer.Double Transfer.Geometric

universe a e w r
variable {A : Double.{a}} {E : Double.{e}} {W : Double.{w}} {V : Double.{r}}
  {p : Hom E A} {x y : Hom W A} {f : Directed x y} {u : Sec p x} {v : Sec p y}

namespace Horn
open Vertical

def first : Hom intervalObject rim where
  app a := ⟨e01.comp a,2,by decide,fun i => by
    simp only [e01, Arrow.comp, Arrow.two]; split <;> decide⟩
  nat _ _ _ := rfl

def last : Hom intervalObject rim where
  app a := ⟨e12.comp a,0,by decide,fun i => by
    simp only [e12, Arrow.comp, Arrow.two]; split <;> decide⟩
  nat _ _ _ := rfl

def origin (W : Double) := (base W first).comp (pinAt W 0)

theorem boundary_eq (s : Strict p) {l k : Hom (prod W rim) E} (h : p.comp l = p.comp k)
    (e : l.comp (origin W) = k.comp (origin W)) : l = k := by
  have a : l.comp (base W first) = k.comp (base W first) :=
    s.determine (congrArg (fun q => Hom.comp q (base W first)) h) e
  have b : l.comp (base W last) = k.comp (base W last) :=
    s.determine (congrArg (fun q => Hom.comp q (base W last)) h)
      (congrArg (fun q => Hom.comp q (pinAt W 1)) a)
  apply Hom.ext
  intro m n z
  obtain ⟨j,u,v⟩ := z.2.property
  rcases (show ∀ j : Fin 3, j ≠ 1 → j = 0 ∨ j = 2 by decide) _ u with rfl|rfl
  · have t : z.2 = last.app (n := n) (late.comp z.2.val) :=
      Subtype.ext (Arrow.ext fun i =>
        (show ∀ j : Fin 3, j ≠ 0 → j = e12 (late j) by decide) _ (v i))
    exact (congrArg (fun y => l.app (z.1,y)) t).trans ((Hom.at b (z.1,late.comp z.2.val)).trans
      (congrArg (fun y => k.app (z.1,y)) t.symm))
  · have t : z.2 = first.app (n := n) (early.comp z.2.val) :=
      Subtype.ext (Arrow.ext fun i =>
        (show ∀ j : Fin 3, j ≠ 2 → j = e01 (early j) by decide) _ (v i))
    exact (congrArg (fun y => l.app (z.1,y)) t).trans ((Hom.at a (z.1,early.comp z.2.val)).trans
      (congrArg (fun y => k.app (z.1,y)) t.symm))

variable (s : Strict p) {t : Hom (prod W (simplexAt 2)) A}
  (b : Sec p (t.comp (base W incl)))

/-- Every lifting problem on the inner horn of a triangle has a filler. -/
def fill : Extension.Body (a := t) (i := incl) b :=
  let u : Sec p (t.comp (Cone.vertex W 0)) := b.pull (origin W)
  let a := Cone.fill s t u
  ⟨a, Sec.ext (boundary_eq s ((a.pull (base W incl)).lies.trans b.lies.symm)
    (congrArg Sec.map (Cone.initial s t u)))⟩

include s in
theorem unique {l k : Hom (prod W (simplexAt 2)) E} (h : p.comp l = p.comp k)
    (g : l.comp (base W incl) = k.comp (base W incl)) : l = k :=
  Cone.unique s h (congrArg (fun a => Hom.comp a (origin W)) g)

variable (r : Inverse (rs55 A))

def extend (a : Hom (prod W rim) E) : Hom (prod W (simplexAt 2)) E :=
  (fill s (t := Geometric.Strict.fill (strict r) (p.comp a))
    ⟨a, (Geometric.Strict.computes _ _).symm⟩).sectionOn.map

theorem computes (a : Hom (prod W rim) E) : (extend s r a).comp (base W incl) = a :=
  congrArg Sec.map (fill s (t := Geometric.Strict.fill (strict r) (p.comp a))
    ⟨a, (Geometric.Strict.computes _ _).symm⟩).boundary

include s r in
theorem cancel {l k : Hom (prod W (simplexAt 2)) E}
    (g : l.comp (base W incl) = k.comp (base W incl)) : l = k :=
  unique s (Geometric.Strict.cancel (strict r) (congrArg p.comp g)) g

def inverse : Inverse (restrict incl E) := by
  let b := uncurry (Hom.id (Double.power rim E))
  let g := curry (extend s r b)
  have e : (restrict incl E).comp g = .id _ := by
    apply uncurry_inj
    change (uncurry (curry (extend s r b))).comp (base _ incl) = b
    rw [uncurry_curry, computes]
  refine ⟨g, uncurry_inj (cancel s r ?_), e⟩
  exact congrArg uncurry (congrArg (fun k => Hom.comp k (restrict incl E)) e)

end Horn

def Strict.segal (s : Strict p) (r : Inverse (rs55 A)) : Inverse (rs55 E) :=
  (restrictionSquare (liftSquare hornSquare) E).symm.transfer (Horn.inverse s r)

end RSTT.Simplicial.Families.Covariant
