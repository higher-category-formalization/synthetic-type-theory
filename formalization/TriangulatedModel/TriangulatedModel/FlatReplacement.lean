import TriangulatedModel.FiniteProducts

/-!
# Modal factorization

The flat image of a display has Kan fibers but need not have the
injective lifting property. Replace it once over the base, then vary
the parameters by pullback. The comparison remains anodyne after any
further sequence of modes and any base change (DU, Lemma 4.12).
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

structure Stable (F : Cubes.{u} ⥤ Cubes.{u}) : Prop where
  rows {E B : Cubes.{u}} (p : E ⟶ B) : RowFib p → RowFib (F.map p)
  trivial {X Y : Cubes.{u}} (i : X ⟶ Y) :
    trivialCofibrations _ i → trivialCofibrations _ (F.map i)

theorem plain : Stable (𝟭 Cubes.{u}) :=
  ⟨fun _ h => h, fun _ h => h⟩

theorem flat : Stable discrete.{u} :=
  ⟨fun _ h _ => h (op star), fun i h => flat_quillen.map_trivialCofibration i h⟩

theorem opStable : Stable opposite.{u} :=
  ⟨fun _ h j => h (reverse.op.obj j), fun i h => reverse_quillen.map_trivialCofibration i h⟩

theorem sharp_fibration {E B : Cubes.{u}} (p : E ⟶ B) (h : RowFib p) :
    Fibration (sharp.map p) := by
  rw [fibration_iff, ← trivialCofibrations_rlp]
  intro X Y i hi
  have : Fibration (point.map p) := h (op star)
  exact (pointCodiscrete.hasLiftingProperty_iff i (point.map p)).mp
    (MorphismProperty.hasLiftingProperty_of_wfs _ _
      (point_quillen.map_trivialCofibration _ hi) (mem_fibrations _))

theorem sharpStable : Stable sharp.{u} :=
  ⟨fun p h j => Rows.component _ (sharp_fibration p h) j, sharp_trivial⟩

theorem opposite_fibration {E B : Cubes.{u}} (p : E ⟶ B) [Fibration p] :
    Fibration (opposite.map p) := by
  rw [fibration_iff, ← trivialCofibrations_rlp]
  intro X Y i hi
  exact (oppositeSelf.hasLiftingProperty_iff i p).mp
    (MorphismProperty.hasLiftingProperty_of_wfs _ _
      (reverse_quillen.map_trivialCofibration _ hi) (mem_fibrations _))

variable {F G : Cubes.{u} ⥤ Cubes.{u}} {E B : Cubes.{u}}

theorem Stable.comp (h : Stable F) (g : Stable G) : Stable (F ⋙ G) :=
  ⟨fun p hp => g.rows _ (h.rows p hp),fun i hi => g.trivial _ (h.trivial i hi)⟩

def over (F : Cubes.{u} ⥤ Cubes.{u}) (p : Over B) : Over (F.obj B) := Over.mk (F.map p.hom)

def step (F : Cubes.{u} ⥤ Cubes.{u}) {p q : Over B} (i : p ⟶ q) : over F p ⟶ over F q :=
  Over.homMk (F.map i.left) (by
    change F.map i.left ≫ F.map q.hom = F.map p.hom
    rw [← F.map_comp, Over.w])

theorem stable_step (h : Stable F) {p q : Over B} (i : p ⟶ q)
    (hp : RowFib p.hom) (hq : RowFib q.hom) [Mono i.left] [WeakEquivalence i.left]
    (z : Over (F.obj B)) : trivialCofibrations _ ((act (step F i)).app z).left := by
  have h' : trivialCofibrations _ (step F i).left :=
    h.trivial _ ((mem_trivialCofibrations_iff _).mpr
      ⟨(cof_iff _).mpr inferInstance, inferInstance⟩)
  obtain ⟨c,w⟩ := (mem_trivialCofibrations_iff _).mp h'
  have := (cof_iff _).mp c
  exact trivial _ _ (h.rows _ hp) (h.rows _ hq)

variable (F) (p : E ⟶ B)

abbrev factor := replace (Over.mk (F.map p))

theorem factor_fibration : Fibration (factor F p).q.hom := (factor F p).fib

theorem factor_eq : (factor F p).i.left ≫ (factor F p).q.hom = F.map p :=
  Over.w (factor F p).i

variable {F}

theorem anodyne (h : Stable F) (g : Stable G) [hp : Fibration p]
    (z : Over (G.obj (F.obj B))) :
    trivialCofibrations _ ((act (step G (factor F p).i)).app z).left :=
  stable_step g _ (h.rows p (fun j => Rows.component p hp j)) (row_q (factor F p)) z

theorem flat_after (g : Stable G) [Fibration p] (z : Over (G.obj (discrete.obj B))) :
    trivialCofibrations _ ((act (step G (factor discrete p).i)).app z).left :=
  anodyne _ flat g z

variable (R : Replacement (Over.mk (F.map p)))

/-- Pull back one chosen factorization of a local universe display. -/
def atParameter (h : Stable F) [hp : Fibration p] (x : Over (F.obj B)) :
    Replacement (Over.mk (first x (Over.mk (F.map p)))) := by
  let r := R
  have ht := trivial r.i x (h.rows p (fun j => Rows.component p hp j)) (row_q r)
  obtain ⟨c,w⟩ := (mem_trivialCofibrations_iff _).mp ht
  exact { q := Over.mk (first x r.q)
          i := Over.homMk ((act r.i).app x).left (act_first _ _)
          mono := (cof_iff _).mp c
          weak := w
          fib := (fibration_iff _).mpr ((fibrations _).of_isPullback
            (IsPullback.of_hasPullback _ _).flip (mem_fibrations r.q.hom)) }

variable (h : Stable F) [Fibration p] {x y : Over (F.obj B)} (j : x ⟶ y)

theorem parameter_square (h : Stable F) :
    IsPullback (atParameter p R h x).q.hom (changeBase j R.q)
      j.left (atParameter p R h y).q.hom :=
  change_square j _

theorem comparison_square (h : Stable F) :
    IsPullback (atParameter p R h x).i.left (changeBase j (Over.mk (F.map p)))
      (changeBase j R.q) (atParameter p R h y).i.left :=
  intersection _ _

theorem parameter_anodyne (h : Stable F) (g : Stable G) (z : Over (G.obj x.left)) :
    trivialCofibrations _ ((act (step G (atParameter p R h x).i)).app z).left := by
  apply stable_step g _ _ (row_q (atParameter p R h x))
  intro d
  have := h.rows p (fun j => Rows.component p ‹Fibration p› j) d
  exact (fibration_iff _).mpr ((fibrations _).of_isPullback
    ((IsPullback.of_hasPullback x.hom (F.map p)).flip.app d) (mem_fibrations _))

end Modal
end RSTT.Triangulated
