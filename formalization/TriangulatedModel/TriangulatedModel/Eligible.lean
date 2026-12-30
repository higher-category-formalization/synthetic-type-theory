import TriangulatedModel.Codes

/-!
# The subobject of objectwise Kan families

Every simplex in this subobject comes from a Cartesian square with
objectwise Kan left map. Testing a horn with that simplex as base thus
supplies an actual lift in the restricted family.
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

namespace Universe

variable {E B X Y D A : Cubes.{u}} {p : E ⟶ B}

def RowFib (p : E ⟶ B) : Prop := ∀ j, Fibration (p.app j)

def Good (p : E ⟶ B) {j : Shapeᵒᵖ} {d : SimplexCategoryᵒᵖ} (y : (B.obj j).obj d) :=
  ∃ (X Y : Cubes.{u}) (q : X ⟶ Y) (k : X ⟶ E) (f : Y ⟶ B) (x : (Y.obj j).obj d),
    IsPullback k q p f ∧ RowFib q ∧ (f.app j).app d x = y

def locus (p : E ⟶ B) : Cubes.{u} where
  obj j :=
    { obj := fun d => {y : (B.obj j).obj d // Good p y}
      map := fun {d e} a => ↾fun y => ⟨(B.obj j).map a y.val, by
        obtain ⟨X,Y,q,k,f,x,h,hq,hx⟩ := y.2
        exact ⟨X,Y,q,k,f,(Y.obj j).map a x,h,hq, (ConcreteCategory.congr_hom
          ((f.app j).naturality a) x).trans (congrArg ((B.obj j).map a) hx)⟩⟩
      map_id := by
        intro d
        apply ConcreteCategory.hom_ext
        intro x
        apply Subtype.ext; exact (ConcreteCategory.congr_hom ((B.obj j).map_id d) x.val)
      map_comp := by
        intro d e r a b
        apply ConcreteCategory.hom_ext
        intro x
        apply Subtype.ext; exact (ConcreteCategory.congr_hom ((B.obj j).map_comp a b) x.val) }
  map {j l} a :=
    { app := fun d => ↾fun y => ⟨(B.map a).app d y.val, by
        obtain ⟨X,Y,q,k,f,x,h,hq,hx⟩ := y.2
        exact ⟨X,Y,q,k,f,(Y.map a).app d x,h,hq, (ConcreteCategory.congr_hom
          (NatTrans.congr_app (f.naturality a) d) x).trans (congrArg ((B.map a).app d) hx)⟩⟩
      naturality := by
        intro d e g
        apply ConcreteCategory.hom_ext
        intro x
        apply Subtype.ext; exact (ConcreteCategory.congr_hom ((B.map a).naturality g) x.val) }
  map_id := by
    intro j
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext; exact (ConcreteCategory.congr_hom (NatTrans.congr_app (B.map_id j) d) x.val)
  map_comp := by
    intro j l m a b
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext; exact (ConcreteCategory.congr_hom (NatTrans.congr_app (B.map_comp a b) d) x.val)

def inclusion (p : E ⟶ B) : locus p ⟶ B where
  app _ := { app := fun _ => ↾fun y => y.val, naturality := by intros; rfl }
  naturality := by intros; rfl

instance inclusion_mono (p : E ⟶ B) : Mono (inclusion p) := by
  rw [NatTrans.mono_iff_mono_app]
  intro j
  rw [NatTrans.mono_iff_mono_app]
  exact fun d => (mono_iff_injective _).mpr Subtype.val_injective

abbrev display (p : E ⟶ B) := pullback.snd p (inclusion p)

variable {q : X ⟶ Y} {k : X ⟶ E} {f : Y ⟶ B} (s : IsPullback k q p f)

def code (s : IsPullback k q p f) (h : RowFib q) : Y ⟶ locus p where
  app j :=
    { app := fun d => ↾fun x => ⟨(f.app j).app d x,X,Y,q,k,f,x,s,h,rfl⟩
      naturality := by
        intro d e a
        apply ConcreteCategory.hom_ext
        intro x
        apply Subtype.ext; exact (ConcreteCategory.congr_hom ((f.app j).naturality a) x) }
  naturality := by
    intro j l a
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext; exact (ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality a) d) x)

theorem code_comp (h : RowFib q) : code s h ≫ inclusion p = f := rfl

def mark (s : IsPullback k q p f) (h : RowFib q) :=
  pullback.lift k (q ≫ code s h) (by rw [Category.assoc, code_comp, s.w])

theorem code_square (h : RowFib q) : IsPullback (mark s h) q (display p) (code s h) := by
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
  rw [mark, pullback.lift_fst, code_comp]
  exact s

theorem eligible (p : E ⟶ B) : RowFib (display p) := by
  intro j
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro K L i hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨v⟩⟩ := hi
  constructor
  intro a b sq
  let y := SSet.yonedaEquiv b
  obtain ⟨X,Y,q,k,f,x,s,hq,hx⟩ := y.2
  let c := code s hq
  let g : Δ[n+1] ⟶ Y.obj j := SSet.yonedaEquiv.symm x
  have hg : g ≫ c.app j = b := by
    have he : (c.app j).app _ x = y := Subtype.ext hx
    unfold g
    rw [ SSet.yonedaEquiv_symm_comp, he]
    exact SSet.yonedaEquiv.symm_apply_apply b
  let pb := (code_square s hq).app j
  let i := (SSet.horn (n+1) v).ι
  have e : a ≫ (display p).app j = (i ≫ g) ≫ c.app j := by
    rw [Category.assoc, hg]
    exact sq.w
  have t : CommSq (pb.lift a (i ≫ g) e) i (q.app j) g := ⟨pb.lift_snd _ _ _⟩
  have := hq j
  refine CommSq.HasLift.mk' ⟨t.lift ≫ (mark s hq).app j, ?_, ?_⟩
  · rw [← Category.assoc, t.fac_left, pb.lift_fst]
  · rw [Category.assoc, pb.w, ← Category.assoc, t.fac_right, hg]

end Universe
end RSTT.Triangulated
