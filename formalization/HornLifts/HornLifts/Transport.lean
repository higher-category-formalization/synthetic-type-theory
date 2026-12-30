import HornLifts.Triangles
import LeanFormalizations.Quasicategories.ConeFibersPushouts

/-!
# An actual path in the outer horn

Work in the pullback over the walking arrow. In Cartesian orientation the
shared vertex is the target. Its equality is represented by a coherent
isomorphism inside the target fiber. Composing the second edge with that
path uses an inner horn. The free long edge then supplies the boundary
of the outer horn.
-/

open CategoryTheory Limits MorphismProperty SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.CartesianTriangle (read pack read_pack read_injective)
open scoped Simplicial CategoryTheory.Prod

universe u
noncomputable section
namespace RSTT.Grothendieck.HornLifts
set_option backward.isDefEq.respectTransparency false

variable {Y : SSet.{u}} {q : Y ⟶ Δ[1]} {a : Δ[1] ⟶ Y}

theorem faceDeg (i : Fin 2) :
    stdSimplex.δ.{u} i.succ ≫ stdSimplex.σ (i : Fin 2) = 𝟙 Δ[1] := by
  change stdSimplex.map _ ≫ stdSimplex.map _ = _
  rw [← CategoryTheory.Functor.map_comp, show SimplexCategory.δ i.succ ≫ SimplexCategory.σ i =
    𝟙 ⦋1⦌ by fin_cases i <;> decide, CategoryTheory.Functor.map_id]

theorem middleDeg (i : Fin 2) :
    stdSimplex.δ.{u} (1 : Fin 3) ≫ stdSimplex.σ i = 𝟙 Δ[1] := by
  change stdSimplex.map _ ≫ stdSimplex.map _ = _
  rw [← CategoryTheory.Functor.map_comp, show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ i =
    𝟙 ⦋1⦌ by fin_cases i <;> decide, CategoryTheory.Functor.map_id]

theorem lastDegZero :
    stdSimplex.δ.{u} (0 : Fin 3) ≫ stdSimplex.σ 0 = 𝟙 Δ[1] := by
  change stdSimplex.map _ ≫ stdSimplex.map _ = _
  rw [← CategoryTheory.Functor.map_comp, show SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ 0 =
    𝟙 ⦋1⦌ by decide, CategoryTheory.Functor.map_id]

theorem lastDegOne :
    stdSimplex.δ.{u} (0 : Fin 3) ≫ stdSimplex.σ 1 =
      stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ 0 := by
  change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  congr 1
  decide

/-- An edge over the interval, a competing edge over the same interval
and a path from the second target to the first, in that fiber. -/
structure Input (q : Y ⟶ Δ[1]) (a : Δ[1] ⟶ Y) where
  over : a ≫ q = 𝟙 _
  other : Δ[1] ⟶ Y
  other_over : other ≫ q = 𝟙 _
  path : coherentIso ⟶ Y
  vertical : path ≫ q = stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ 0
  first : stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm coherentIso.hom.edge ≫ path =
    stdSimplex.δ 0 ≫ other
  last : stdSimplex.δ 0 ≫ SSet.yonedaEquiv.symm coherentIso.hom.edge ≫ path =
    stdSimplex.δ 0 ≫ a

variable (d : Input q a)

abbrev Input.seam := SSet.yonedaEquiv.symm coherentIso.hom.edge ≫ d.path

def Input.inner : Data q d.seam 1 where
  side := d.other
  base := stdSimplex.σ 1
  end_eq := d.first.symm
  last_eq := by
    rw [lastDegOne, seam, Category.assoc, d.vertical, ← Category.assoc]
    exact congrArg (· ≫ stdSimplex.δ (0 : Fin 2)) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  side_eq := (faceDeg 1).trans d.other_over.symm

/-- All choices of transport along the given path. -/
abbrev Input.transports := d.inner.space

theorem readRestrictTo {s : Δ[1] ⟶ Y} {y : Δ[0] ⟶ Y} (e : stdSimplex.δ 0 ≫ s = y)
    (v : Δ[0] ⟶ leftJoinExtensions s) :
    read (v ≫ leftJoinExtensionsRestrictTo _ e) = stdSimplex.δ 1 ≫ read v := by
  subst y
  rw [leftJoinExtensionsRestrictTo, eqToHom_refl, Category.comp_id]
  exact readFace 0 v

private theorem post_restrict {s : Δ[1] ⟶ Y} (e : stdSimplex.δ 0 ≫ s = stdSimplex.δ 0 ≫ a)
    (q : Y ⟶ Δ[1]) :
    leftJoinExtensionsRestrictTo _ e ≫ post q a 0 =
      leftJoinExtensionsPostcomp s q ≫ leftJoinExtensionsRestrictTo (stdSimplex.δ 0)
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) e).trans (Category.assoc _ _ _))) := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro z
  apply Under.UnderMorphism.ext
  simp only [CategoryTheory.NatTrans.comp_app, ConcreteCategory.comp_apply]
  rw [leftJoinExtensionsRestrictTo_app_right]
  change ((((leftJoinExtensionsRestrictTo _ e).app n z).right ≫ q) ≫ 𝟙 _) =
    simplicialJoinBifunctor.map _ ≫ z.right ≫ q
  rw [leftJoinExtensionsRestrictTo_app_right, Category.comp_id, Category.assoc]

def Input.outerBase : Δ[0] ⟶ leftJoinExtensions (a ≫ q) :=
  pack (stdSimplex.σ 0) (by rw [← Category.assoc, lastFace, lastDegZero, d.over])

def Input.normalize : d.transports ⟶ horns q a 0 :=
  pullback.lift
    (pullback.fst (restrict q d.seam 1) d.inner.point ≫ leftJoinExtensionsRestrictTo _ d.last)
    (pullback.snd _ _ ≫ d.outerBase) (by
      have h :
          pullback.fst (restrict q d.seam 1) d.inner.point ≫ leftJoinExtensionsPostcomp d.seam q =
          pullback.snd _ _ ≫ d.inner.point ≫ pullback.snd _ _ := by
        rw [← Category.assoc, ← pullback.condition, Category.assoc (pullback.fst _ _), restrict,
          leftJoinExtensionsRelativeComparison_snd]
      rw [Category.assoc, post_restrict, ← Category.assoc (pullback.fst _ _), h,
        Category.assoc (pullback.snd _ _), Category.assoc (pullback.snd _ _)]
      apply congrArg (pullback.snd _ _ ≫ ·)
      apply read_injective
      rw [readRestrictTo, Data.point_snd, res, readFace, outerBase, read_pack]
      exact (middleDeg 1).trans (middleDeg 0).symm)

/-- The two triangles share the transported edge. -/
abbrev Input.fillers := pullback (restrict q a 0) d.normalize

end RSTT.Grothendieck.HornLifts
