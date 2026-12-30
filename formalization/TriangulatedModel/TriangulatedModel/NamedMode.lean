import TriangulatedModel.FlatReplacement
import TriangulatedModel.Extension

/-!
# Replacing a named modal type

For a display with a chosen Cartesian square, use the factorization of
the generic display. The comparison is from the actual image of the
given type, and commutes with substitution in the naming square.
-/
open CategoryTheory Opposite Limits
open TinyInterval.Derived
open scoped Simplicial

noncomputable section
namespace RSTT.Triangulated

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

open HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
attribute [local instance] kanQuillenModelCategory


namespace Modal

open Universe Universe.Split

variable {E X V B : Cubes.{u}} {p : V ⟶ B} {a : X ⟶ B} {k : E ⟶ V} {d : E ⟶ X}
    (s : IsPullback k d p a)
    {F G : Cubes.{u} ⥤ Cubes.{u}} [F.IsRightAdjoint] (h : Stable F) [hp : Fibration p]

abbrev context (F : Cubes.{u} ⥤ Cubes.{u}) (a : X ⟶ B) : Over (F.obj B) := Over.mk (F.map a)

variable (R : Replacement (Over.mk (F.map p)))

abbrev displayed (a : X ⟶ B) := atParameter p R h (context F a)

def introduce (s : IsPullback k d p a) :
    F.obj E ⟶ (displayed h R a).q.left :=
  (s.map F).flip.isoPullback.hom ≫ (displayed h R a).i.left

theorem introduce_over (s : IsPullback k d p a) :
    introduce h R s ≫ (displayed h R a).q.hom = F.map d := by
  rw [introduce, Category.assoc, Over.w]
  exact (s.map F).flip.isoPullback_hom_fst

def named (s : IsPullback k d p a) : Replacement (Over.mk (F.map d)) :=
  { q := (displayed h R a).q
    i := Over.homMk (introduce h R s) (introduce_over h R s)
    mono := by change Mono (introduce h R s); unfold introduce; infer_instance
    weak := by change WeakEquivalence (introduce h R s); unfold introduce; infer_instance
    fib := (displayed h R a).fib }

theorem named_anodyne (s : IsPullback k d p a) [hd : Fibration d]
    (g : Stable G) (z : Over (G.obj (F.obj X))) :
    trivialCofibrations _ ((act (step G (named h R s).i)).app z).left :=
  stable_step g _ (h.rows d (fun j => Rows.component d hd j)) (row_q (named h R s)) z

variable {E' X' : Cubes.{u}} {a' : X' ⟶ B} {k' : E' ⟶ V} {d' : E' ⟶ X'}
    (s' : IsPullback k' d' p a') {f : X' ⟶ X} (w : f ≫ a = a')

def changeCode (F : Cubes.{u} ⥤ Cubes.{u}) (w : f ≫ a = a') :
    context F a' ⟶ context F a :=
  Over.homMk (F.map f) ((F.map_comp f a).symm.trans (congrArg F.map w))

theorem substitute (s : IsPullback k d p a) (s' : IsPullback k' d' p a')
    (w : f ≫ a = a') (t : E' ⟶ E) (wt : t ≫ k = k') (wd : t ≫ d = d' ≫ f) :
    introduce h R s' ≫ changeBase (changeCode F w) R.q =
      F.map t ≫ introduce h R s := by
  have r : (s'.map F).flip.isoPullback.hom ≫
      changeBase (changeCode F w) (Over.mk (F.map p)) = F.map t ≫ (s.map F).flip.isoPullback.hom := by
    apply pullback.hom_ext (f := F.map a) (g := F.map p)
    · rw [Category.assoc, Category.assoc, IsPullback.isoPullback_hom_fst]
      refine (congrArg ((s'.map F).flip.isoPullback.hom ≫ ·)
        (change_first (changeCode F w) (Over.mk (F.map p)))).trans ?_
      rw [← Category.assoc]
      change (_ ≫ pullback.fst (F.map a') (F.map p)) ≫ F.map f = _
      rw [IsPullback.isoPullback_hom_fst, ← F.map_comp, ← F.map_comp, wd]
    · rw [Category.assoc, Category.assoc, IsPullback.isoPullback_hom_snd]
      refine (congrArg ((s'.map F).flip.isoPullback.hom ≫ ·)
        (change_second (changeCode F w) (Over.mk (F.map p)))).trans ?_
      change _ ≫ pullback.snd (F.map a') (F.map p) = _
      rw [IsPullback.isoPullback_hom_snd, ← F.map_comp, wt]
  rw [introduce, introduce, Category.assoc, (comparison_square p R (changeCode F w) h).w,
    ← Category.assoc, r, Category.assoc]

end Modal
end RSTT.Triangulated
