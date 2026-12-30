import FamilyTransfer.Lifts.Lifting

/-!
# A strict test of RS §7 and 8.18

Horizontal constancy allows arbitrary vertical simplicial structure.
Equalities of sections below are external equalities of natural maps.
-/
namespace RSTT.Simplicial.Families.Covariant
open Transfer Transfer.Double Transfer.Geometric

universe a e w r
variable {A : Double.{a}} {E : Double.{e}} {W : Double.{w}} {V : Double.{r}}
  {p : Hom E A} {x y : Hom W A} {u v : Sec p x}

def vertical (K : Space) : Double where
  level _ n := K.level n
  pull _ j z := K.pull j z
  id z := K.id z
  comp _ i _ j z := K.comp i j z

/-- A strict version of evaluation at zero being an equivalence. -/
abbrev Discrete (A : Double) := Inverse (atEnd A 0)

namespace Discrete

private theorem top_edge {K : Space} (l : Hom (prod W intervalObject) (vertical K))
    {m n} (z : W.level m n) (i : Fin 2) :
    l.app (W.pull (Arrow.vertex 0) (.id n) z, constAt i) =
    l.app (W.pull (constAt (0 : Fin (m+1)) : Arrow 1 m) (.id n) z, Arrow.id 1) := by
  let a : Arrow 1 m := constAt 0
  have h := (l.nat (Arrow.vertex i) (.id n) (W.pull a (.id n) z, Arrow.id 1)).trans (K.id _)
  refine Eq.trans ?_ h
  exact congrArg l.app (Prod.ext (W.comp a (.id n) (.vertex i) (.id n) z).symm rfl)

/-- Restrict the W-coordinate to a vertex and connect its two copies
by the identity simplex of the interval. -/
theorem constant {K : Space} (l : Hom (prod W intervalObject) (vertical K)) :
    l = (l.comp (pinAt W 0)).comp (fst _ _) := by
  apply Hom.ext
  intro m n z
  have atVertex (t : Arrow m 1) :
      l.app (W.pull (Arrow.vertex 0) (.id n) z.1, constAt (t 0)) = l.app (z.1, t) :=
    (l.nat (Arrow.vertex 0) (.id n) (z.1,t)).trans (K.id _)
  exact (atVertex z.2).symm.trans ((top_edge l z.1 _).trans
    ((top_edge l z.1 0).symm.trans (atVertex (constAt 0))))

def ofConstant
    (h : ∀ l : Hom (prod (Double.power intervalObject A) intervalObject) A,
      l = (l.comp (pinAt _ 0)).comp (fst _ _)) : Discrete A where
  inv := curry (fst A intervalObject)
  left := by
    apply uncurry_inj
    rw [uncurry_pre, uncurry_curry]
    exact (h (uncurry (Hom.id (Double.power intervalObject A)))).symm
  right := at_curry _ _

def horizontalConstant (K : Space) : Discrete (vertical K) := ofConstant constant

theorem freeze (s : Discrete A) (l : Hom (prod W intervalObject) A) :
    l = (l.comp (pinAt W 0)).comp (fst _ _) := by
  have h : (atEnd A 0).comp (curry l) =
      (atEnd A 0).comp (curry ((l.comp (pinAt W 0)).comp (fst _ _))) :=
    (at_curry _ _).trans (at_curry _ _).symm
  exact curry_inj (Hom.ext fun z => (Hom.at s.left ((curry l).app z)).symm.trans
    ((congrArg s.inv.app (Hom.at h z)).trans (Hom.at s.left ((curry ((l.comp (pinAt W 0)).comp (fst _ _))).app z))))

theorem hom_eq (s : Discrete A) (f : Directed x y) : x = y :=
  f.src.symm.trans ((congrArg (fun k => Hom.comp k (pinAt W 1)) (s.freeze f.run)).symm.trans
    f.tgt)

end Discrete

namespace Strict

def stationary (u : Sec p x) : Lift (Directed.refl x) u :=
  ⟨u.map.comp (fst _ _), congrArg (fun k => Hom.comp k (fst _ intervalObject)) u.lies, rfl⟩

/-- In a single fiber, the strict analogue of idtoarr. -/
def idtoarr (h : u = v) : Dhom (Directed.refl x) u v := by
  cases h
  exact (stationary u).arrow

theorem toEq (s : Strict p) (d : Dhom (Directed.refl x) u v) : u = v :=
  congrArg Sigma.fst ((s.outgoing (stationary u).pack).symm.trans (s.outgoing ⟨v,d⟩))

theorem idtoarr_toEq (s : Strict p) (d : Dhom (Directed.refl x) u v) :
    idtoarr (s.toEq d) = d := by
  have h : (⟨v,idtoarr (s.toEq d)⟩ : Outgoing (Directed.refl x) u) = ⟨v,d⟩ :=
    (s.outgoing _).symm.trans (s.outgoing _)
  exact eq_of_heq (Sigma.mk.inj h).2

theorem toEq_idtoarr (s : Strict p) (h : u = v) : s.toEq (idtoarr h) = h := rfl

end Strict
end RSTT.Simplicial.Families.Covariant
