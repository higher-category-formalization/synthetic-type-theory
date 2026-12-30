import TriangulatedModel.ThickFinite
import TriangulatedModel.ThickBounds

/-! A sieve on a represented context containing every sorted
arrow is dense for all comparison-local targets. Pull the sieve
back to any diagram of spaces with a map to the context. -/

open CategoryTheory Opposite TinyInterval.Derived
open scoped Simplicial
namespace RSTT.IntervalSite
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {P Q : Object} {X Y Z : Spaces.{u}}

def represented (P : Object) : Spaces.{u} where
  obj A := (Functor.const _).obj (ULift.{u} (A.unop ⟶ P))
  map i := { app := fun _ => ↾fun a => ⟨i.unop ≫ a.down⟩, naturality := fun _ _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

def coordinate (x : Points P) : represented.{u} P ⟶ interval where
  app _ :=
    { app := fun _ => ↾fun p => ULift.up (reindex p.down (principal x))
      naturality := by intros; rfl }
  naturality := by intros; rfl

abbrev underlying (a : X ⟶ represented P) (A : Objectᵒᵖ) (d : SimplexCategoryᵒᵖ)
    (x : (X.obj A).obj d) : A.unop ⟶ P := ((a.app A).app d x).down

theorem Cover.sorted (m : Y ⟶ X) (h : Cover.Injective m) (a : X ⟶ represented P)
    (r : Cover.Rule.{u}) (e : ∀ A d x, Sorted (underlying a A d x) → ∃ y, (m.app A).app d y = x) :
    r.holds m := by
  classical
  let : Finite (Points P) := finitePoints P.shape
  let : Fintype (Points P) := Fintype.ofFinite _
  apply Cover.finite m r h (fun k : Points P × Points P => a ≫ coordinate k.1)
    (fun k => a ≫ coordinate k.2) Finset.univ
  intro A d x c
  exact e A d x (fun u v => c (u,v) (Finset.mem_univ _))

structure Test (P : Object) where
  holds : ∀ {Q : Object}, (Q ⟶ P) → Prop
  pull : ∀ {Q R : Object} (i : R ⟶ Q) (p : Q ⟶ P), holds p → holds (i ≫ p)

namespace Test
variable (w : Test P) (a : X ⟶ represented P)

def Covered := ∀ ⦃Q : Object⦄ (p : Q ⟶ P), Sorted p → w.holds p

theorem vert {A : Objectᵒᵖ} {d e : SimplexCategoryᵒᵖ} (i : d ⟶ e)
    {x : (X.obj A).obj d} (h : w.holds (underlying a A d x)) :
    w.holds (underlying a A e ((X.obj A).map i x)) := by
  have k : underlying a A e ((X.obj A).map i x) = underlying a A d x :=
    congrArg ULift.down (ConcreteCategory.congr_hom ((a.app A).naturality i) x)
  rw [k]
  exact h

theorem horiz {A B : Objectᵒᵖ} {d : SimplexCategoryᵒᵖ} (i : A ⟶ B)
    {x : (X.obj A).obj d} (h : w.holds (underlying a A d x)) :
    w.holds (underlying a B d ((X.map i).app d x)) := by
  have k : underlying a B d ((X.map i).app d x) = i.unop ≫ underlying a A d x :=
    congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app (a.naturality i) d) x)
  rw [k]
  exact w.pull _ _ h

def locus : Spaces.{u} where
  obj A :=
    { obj := fun d => {x // w.holds (underlying a A d x)}
      map := fun i => ↾fun x => ⟨_,w.vert a i x.2⟩
      map_id := by
        intro d
        ext x
        exact (ConcreteCategory.congr_hom ((X.obj A).map_id d) x.val)
      map_comp := by
        intro d e k f g
        ext x
        exact (ConcreteCategory.congr_hom ((X.obj A).map_comp f g) x.val) }
  map f :=
    { app := fun _ => ↾fun x => ⟨_,w.horiz a f x.2⟩
      naturality := by
        intro d e i
        ext x
        exact (ConcreteCategory.congr_hom ((X.map f).naturality i) x.val) }
  map_id := by
    intro A
    ext d x
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_id A) d) x.val)
  map_comp := by
    intro A B C f g
    ext d x
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp f g) d) x.val)

def inclusion : w.locus a ⟶ X where
  app _ := { app := fun _ => ↾fun x => x.val, naturality := by intros; rfl }
  naturality := by intros; rfl

theorem injective : Cover.Injective (w.inclusion a) := fun _ _ _ _ e => Subtype.ext e

theorem applies (h : w.Covered) (r : Cover.Rule.{u}) : r.holds (w.inclusion a) := by
  apply Cover.sorted _ (w.injective a) a r
  exact fun A d x c => ⟨⟨x,h _ c⟩,rfl⟩

theorem dense (h : w.Covered) (hz : Local Z) : Cover.Inverts (w.inclusion a) Z :=
  w.applies a h (Cover.strict hz)

end Test
end
end RSTT.IntervalSite
