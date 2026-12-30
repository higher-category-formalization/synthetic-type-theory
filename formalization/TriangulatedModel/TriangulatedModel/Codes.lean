import TriangulatedModel.Quillen
/-!
# Small families of cubical spaces

A code gives the entire diagram of fibers over one representable.
The universe is one level larger than the fibers. A presentation only
chooses a small type and an equivalence for each fiber, independently
of all the other fibers.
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
abbrev Site := Shapeᵒᵖ × SimplexCategoryᵒᵖ

-- Expose the underlying order hom for judgmental unit and associative laws.
attribute [local semireducible] SimplexCategory.Hom

variable {I J K L : Site}

structure Code (I : Site) where
  slot : ∀ {J : Site}, (I ⟶ J) → Type u
  res : ∀ {J K : Site} (a : J ⟶ K) (z : I ⟶ J), slot z → slot (z ≫ a)
  id : ∀ {J : Site} (z : I ⟶ J) (v), res (𝟙 J) z v = v
  comp : ∀ {J K L : Site} (a : J ⟶ K) (b : K ⟶ L) (z : I ⟶ J) (v),
    res b (z ≫ a) (res a z v) = res (a ≫ b) z v

def Code.pull (a : I ⟶ J) (F : Code.{u} I) : Code.{u} J where
  slot z := F.slot (a ≫ z)
  res b z := F.res b (a ≫ z)
  id z := F.id (a ≫ z)
  comp b c z := F.comp b c (a ≫ z)

def codes : Raw.{u+1} where
  obj := Code.{u}
  map a := ↾fun F => F.pull a
  map_id _ := rfl
  map_comp _ _ := rfl

def terms : Raw.{u+1} where
  obj I := Σ F : Code.{u} I, F.slot (𝟙 I)
  map a := ↾fun x => ⟨x.1.pull a, x.1.res a (𝟙 _) x.2⟩
  map_id I := by
    apply ConcreteCategory.hom_ext; intro x
    exact congrArg (Sigma.mk x.1) (x.1.id _ _)
  map_comp a b := by
    apply ConcreteCategory.hom_ext; intro x
    exact congrArg (Sigma.mk (x.1.pull (a ≫ b))) (x.1.comp a b (𝟙 _) x.2).symm

def forget : terms.{u} ⟶ codes.{u} where
  app _ := ↾fun x => x.1
  naturality := by intros; rfl

variable {E B : Raw.{u+1}} {p : E ⟶ B}

abbrev Fiber (p : E ⟶ B) (y : B.obj I) := { e : E.obj I // p.app I e = y }

structure Piece (p : E ⟶ B) (y : B.obj I) where
  slot : Type u
  read : slot ≃ Fiber p y

abbrev Chart (p : E ⟶ B) := ∀ {I : Site} (y : B.obj I), Piece p y

def Sized (p : E ⟶ B) := ∀ (I : Site) (y : B.obj I), Small.{u} (Fiber p y)

def shrink (h : Sized p) : Chart p :=
  fun {I} y => by
    letI := h I y
    exact ⟨Shrink.{u} (Fiber p y), (equivShrink _).symm⟩

def genericChart : Chart forget.{u} :=
  fun {I} F =>
    ⟨F.slot (𝟙 I),
      { toFun := fun v => ⟨⟨F,v⟩, rfl⟩
        invFun := fun x => cast (congrArg (fun G : Code I => G.slot (𝟙 I)) x.2) x.1.2
        left_inv := fun _ => rfl
        right_inv := by
          rintro ⟨⟨G,v⟩,h⟩
          change G = F at h
          cases h
          rfl }⟩

theorem sized_of_chart (S : Chart p) : Sized p :=
  fun _ y => small_of_injective (S y).read.symm.injective

theorem nat (p : E ⟶ B) (a : I ⟶ J) (e : E.obj I) :
    p.app J (E.map a e) = B.map a (p.app I e) := ConcreteCategory.congr_hom (p.naturality a) e

namespace Chart

variable (S : Chart p)

def read (y : B.obj I) (v : (S y).slot) := ((S y).read v).val
def write (y : B.obj I) (e : E.obj I) (h : p.app I e = y) := (S y).read.symm ⟨e,h⟩

theorem over (y : B.obj I) (v : (S y).slot) : p.app I (read S y v) = y :=
  ((S y).read v).property

theorem read_write (y : B.obj I) (e : E.obj I) (h : p.app I e = y) :
    read S y (write S y e h) = e := congrArg Subtype.val ((S y).read.apply_symm_apply ⟨e,h⟩)

theorem inj (y : B.obj I) : Function.Injective (read S y) :=
  fun _ _ h => (S y).read.injective (Subtype.ext h)

abbrev R (I : Site) : Raw.{u+1} where
  obj J := ULift.{u+1} (I ⟶ J)
  map a := ↾fun z => ⟨z.down ≫ a⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def point (y : B.obj I) : R I ⟶ B where
  app J := ↾fun z => B.map z.down y
  naturality := by
    intro J K a
    apply ConcreteCategory.hom_ext; intro z
    exact ConcreteCategory.congr_hom (B.map_comp z.down a) y

def post (a : I ⟶ J) : R.{u} J ⟶ R.{u} I where
  app K := ↾fun z => ⟨a ≫ z.down⟩
  naturality := by intros; rfl

theorem point_map (a : I ⟶ J) (y : B.obj I) :
    point (B.map a y) = post a ≫ point y := by
  ext K z
  exact (ConcreteCategory.congr_hom (B.map_comp a z.down) y).symm

def localCode (x : R I ⟶ B) : Code.{u} I where
  slot z := (S (x.app _ ⟨z⟩)).slot
  res a z v := write S _ (E.map a (read S (x.app _ ⟨z⟩) v)) (by
    rw [nat, over]
    exact (ConcreteCategory.congr_hom (x.naturality a) ⟨z⟩).symm)
  id z v := inj S _ (by rw [read_write, E.map_id]; rfl)
  comp a b z v := inj S _ (by erw [read_write, read_write, read_write, E.map_comp]; rfl)

def classify : B ⟶ codes.{u} where
  app I := ↾fun y => localCode S (point y)
  naturality := by
    intro I J a
    apply ConcreteCategory.hom_ext; intro y
    exact congrArg (localCode S) (point_map a y)

def element (x : R I ⟶ B) (e : E.obj I) (h : p.app I e = x.app I ⟨𝟙 I⟩) :
    terms.{u}.obj I :=
  ⟨localCode S x, write S _ e h⟩

theorem element_map (a : I ⟶ J) (x : R I ⟶ B) (e : E.obj I)
    (h : p.app I e = x.app I ⟨𝟙 I⟩) :
    terms.map a (element S x e h) =
    element S (post a ≫ x) (E.map a e) (by
      rw [nat, h, ← nat]; rfl) := by
  apply congrArg (Sigma.mk (localCode S (post a ≫ x)))
  apply inj S
  dsimp only [element,localCode]
  erw [read_write, read_write, read_write]

theorem element_congr {x y : R I ⟶ B} {e : E.obj I}
    {h : p.app I e = x.app I ⟨𝟙 I⟩} {k : p.app I e = y.app I ⟨𝟙 I⟩} (w : x = y) :
    element S x e h = element S y e k := by
  cases w
  rfl

def tag : E ⟶ terms.{u} where
  app I := ↾fun e => element S (point (p.app I e)) e (by
    change _ = B.map (𝟙 I) _
    rw [B.map_id]; rfl)
  naturality := by
    intro I J a
    apply ConcreteCategory.hom_ext
    intro e
    exact (element_congr S ((congrArg point (nat p a e)).trans (point_map a _))).trans (element_map S a _ e _).symm

theorem cartesian : IsPullback (tag S) p forget (classify S) := by
  apply IsPullback.of_forall_isPullback_app
  intro I
  rw [Types.isPullback_iff]
  refine ⟨rfl, ?_, ?_⟩
  · rintro e f ⟨u,v⟩
    have h : p.app I e = (point (p.app I f)).app I ⟨𝟙 I⟩ := by
      change _ = B.map (𝟙 I) _
      rw [B.map_id]; exact v
    have w : element S (point (p.app I f)) e h = (tag S).app I f :=
      (element_congr S (congrArg point v.symm)).trans u
    have e' := eq_of_heq (Sigma.mk.inj w).2
    exact (read_write S _ _ h).symm.trans
      ((congrArg (read S _) e').trans (read_write S _ f _))
  · rintro ⟨F,v⟩ y h
    change F = localCode S (point y) at h
    cases h
    let z := (point y).app I ⟨𝟙 I⟩
    have e : z = y := ConcreteCategory.congr_hom (B.map_id I) y
    have t : p.app I (read S z v) = y := (over S _ _).trans e
    refine ⟨read S z v, ?_, t⟩
    have k : p.app I (read S z v) = (point y).app I ⟨𝟙 I⟩ := over S _ _
    refine (element_congr S (h := ?_) (k := k) (congrArg point t)).trans ?_
    apply congrArg (Sigma.mk (localCode S (point y)))
    exact inj S z (read_write S z _ k)

end Chart
end Universe
end RSTT.Triangulated
