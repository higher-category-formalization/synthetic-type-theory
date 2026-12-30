import TriangulatedModel.SplitExtension

/-!
# The universal injective replacement with retraction data

The comparison factors the display over a fixed base. Codes in the
enlarged base are retractions of that comparison. The actual decoding
display is a base change of the original small family.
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

namespace Universe.Split

variable {B : Cubes.{u}}

structure Replacement (p : Over B) where
  q : Over B
  i : p ⟶ q
  mono : Mono i.left
  weak : WeakEquivalence i.left
  fib : Fibration q.hom

attribute [instance] Replacement.mono Replacement.weak Replacement.fib

def replace (p : Over B) : Replacement p :=
  let z := MorphismProperty.factorizationData (trivialCofibrations _) (fibrations _) p.hom
  { q := Over.mk z.p
    i := Over.homMk z.i z.fac
    mono := (cof_iff z.i).mp ((cofibration_iff _).mpr z.hi.1)
    weak := (weakEquivalence_iff _).mpr z.hi.2
    fib := (fibration_iff _).mpr z.hp }

variable {p : Over B} (R : Replacement p)

abbrev U := (object R.i).left
abbrev proj : U R ⟶ B := (object R.i).hom
abbrev Family := pullback (proj R) p.hom
abbrev decode : Family R ⟶ U R := first (object R.i) p
abbrev val : Family R ⟶ p.left := second (object R.i) p

theorem square : IsPullback (val R) (decode R) p.hom (proj R) :=
  (IsPullback.of_hasPullback _ _).flip

theorem generic : Fibration (decode R) := fibration R.i _ (𝟙 _)

theorem row_q : RowFib R.q.hom :=
  fun j => Rows.component _ R.fib j

variable {E X : Cubes.{u}} {d : E ⟶ X} {k : E ⟶ p.left} {f : X ⟶ B}
    (s : IsPullback k d p.hom f)

theorem first_fib (s : IsPullback k d p.hom f) [Fibration d] :
    Fibration (first (Over.mk f) p) := by
  rw [fibration_iff]
  have e' : Arrow.mk d ≅ Arrow.mk (first (Over.mk f) p) :=
    Arrow.isoMk s.flip.isoPullback (Iso.refl _) (s.flip.isoPullback_hom_fst.trans (Category.comp_id _).symm)
  exact ((fibrations _).arrow_mk_iso_iff e').mp (mem_fibrations d)

theorem descend (s : IsPullback k d p.hom f)
    (b : X ⟶ U R) (w : b ≫ proj R = f) :
    ∃ z : E ⟶ Family R, IsPullback z d (decode R) b ∧ z ≫ val R = k := by
  let t := square R
  have e : k ≫ p.hom = (d ≫ b) ≫ proj R := by rw [Category.assoc, w, s.w]
  let z := t.lift k (d ≫ b) e
  have zk : z ≫ val R = k := t.lift_fst _ _ _
  have zd : z ≫ decode R = d ≫ b := t.lift_snd _ _ _
  refine ⟨z, IsPullback.of_right ?_ zd t, zk⟩
  rw [zk,w]
  exact s

theorem classify (s : IsPullback k d p.hom f) [Fibration d] (h : RowFib p.hom) :
    ∃ (b : X ⟶ U R) (z : E ⟶ Family R),
      IsPullback z d (decode R) b ∧ b ≫ proj R = f ∧ z ≫ val R = k := by
  have := first_fib s
  obtain ⟨b⟩ := choose R.i (Over.mk f) h (row_q R)
  obtain ⟨z,sz,wz⟩ := descend R s b.left (Over.w b)
  exact ⟨b.left,z,sz,Over.w b,wz⟩

theorem relative (s : IsPullback k d p.hom f) [Fibration d] (h : RowFib p.hom)
    {A : Cubes.{u}} (j : A ⟶ X) [Mono j] (a : A ⟶ U R) (w : a ≫ proj R = j ≫ f) :
    ∃ (b : X ⟶ U R) (z : E ⟶ Family R),
      IsPullback z d (decode R) b ∧ b ≫ proj R = f ∧ z ≫ val R = k ∧ j ≫ b = a := by
  have := first_fib s
  let L : Over.mk (j ≫ f) ⟶ Over.mk f := Over.homMk j rfl
  have : Mono L.left := inferInstanceAs (Mono j)
  obtain ⟨b,hb⟩ := extend R.i L h (row_q R) (Over.homMk a w)
  obtain ⟨z,sz,wz⟩ := descend R s b.left (Over.w b)
  exact ⟨b.left,z,sz,Over.w b,wz,congrArg (fun m => Over.Hom.left m) hb⟩

end Universe.Split

namespace Universe

abbrev replaced := Split.replace (Over.mk P.{u})
abbrev U := Split.U replaced.{u}
abbrev Total := Split.Family replaced.{u}
abbrev generic : Total.{u} ⟶ U.{u} := Split.decode replaced

theorem small : IsSmall generic.{u} :=
  small_pullback (Split.square replaced) small_P

theorem fibration : Fibration generic.{u} := Split.generic _

theorem classify {E X : Cubes.{u+1}} (d : E ⟶ X) [h : Fibration d] (small : IsSmall d) :
    ∃ (a : X ⟶ U.{u}) (k : E ⟶ Total.{u}), IsPullback k d generic a := by
  obtain ⟨k,f,s⟩ := classify_rows small (fun j => Rows.component _ h j)
  obtain ⟨a,t,e,_⟩ := Split.classify replaced s row_P
  exact ⟨a,t,e⟩

theorem recognized {E X : Cubes.{u+1}} (d : E ⟶ X) :
    (∃ (a : X ⟶ U.{u}) (k : E ⟶ Total.{u}), IsPullback k d generic a) ↔
      IsSmall d ∧ Fibration d := by
  constructor
  · rintro ⟨a,k,s⟩
    have := fibration.{u}
    exact ⟨small_pullback s small, (fibration_iff _).mpr ((fibrations _).of_isPullback s
      (mem_fibrations _))⟩
  · rintro ⟨h,_⟩
    exact classify d h

end Universe
end RSTT.Triangulated
