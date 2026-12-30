import FinLifts.Lifts

/-! # Arity fibers are nerves of finite products of one color category -/

namespace RSTT.FinLifts
open CategoryTheory Limits Opposite
open ClassifyingDiagram ClassifyingDiagram.FinGeometry Simplicial.Transfer.FinStar
open scoped _root_.Simplicial

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

variable {q : Prop} {A : Type} [AddCommGroup A] {n : ℕ}

/-- The category of colors has noninvertible increases and automorphism group
A at every integer. -/
structure Color (A : Type) where
  weight : ℤ

@[ext]
structure Change (x y : Color A) where
  label : A
  le : x.weight ≤ y.weight

instance : SmallCategory (Color A) where
  Hom := Change
  id _ := ⟨0,le_rfl⟩
  comp f g := ⟨f.label + g.label, le_trans f.le g.le⟩
  id_comp _ := Change.ext (zero_add _)
  comp_id _ := Change.ext (add_zero _)
  assoc _ _ _ := Change.ext (add_assoc _ _ _)

abbrev Palette (A : Type) (n : ℕ) := Fin n → Color A

namespace Palette

def enter (q : Prop) (A : Type) [AddCommGroup A] (n : ℕ) :
    Palette A n ⥤ ListObj q A where
  obj x := ⟨n, fun i => (x i).weight⟩
  map {x y} f :=
    ⟨.id _, fun i => (f i).label, .inr (inert_id _), by
      rw [push_id]; exact fun i => Change.le (f i)⟩
  map_id _ := rfl
  map_comp f g := Op.ext rfl (by
    exact congrArg (fun a : Labels A n => a + (fun i => (g i).label))
      (push_id (fun i => (f i).label)).symm)

variable (q A n)

instance : (enter q A n).Faithful where
  map_injective h := funext fun i => Change.ext (congrFun (congrArg Op.label h) i)

theorem over_object (x : ListObj q A) (e : x.arity = n) :
    ∃ y, (enter q A n).obj y = x := by
  subst n
  exact ⟨fun i => ⟨x.color i⟩,rfl⟩

theorem over_arrow {x y : Palette A n} (u : (enter q A n).obj x ⟶ (enter q A n).obj y)
    (h : (forget q A).map u = 𝟙 (⟨n⟩ : Pointed.Size)) :
    ∃ g, (enter q A n).map g = u := by
  change u.base = Based.id n at h
  have b := u.bound
  rw [h] at b
  change push (.id n) (fun i => (x i).weight) ≤ (fun i => (y i).weight) at b
  rw [push_id] at b
  exact ⟨(fun i => (⟨u.label i,b i⟩ : Change (x i) (y i))),Op.ext h.symm rfl⟩

variable {D : Type} [SmallCategory D]

/-- A simplex over the constant base simplex is exactly a simplex of the
product category. The same argument works for arbitrary test categories. -/
theorem lift (F : D ⥤ ListObj q A)
    (e : F ⋙ forget q A = (CategoryTheory.Functor.const D).obj ⟨n⟩) :
    ∃ G : D ⥤ Palette A n, G ⋙ enter q A n = F := by
  choose y h using fun i => over_object q A n (F.obj i)
    (congrArg Pointed.Size.count (CategoryTheory.Functor.congr_obj e i))
  have r {i j : D} (f : i ⟶ j) :
      ∃ g : y i ⟶ y j, (enter q A n).map g =
        eqToHom (h i) ≫ F.map f ≫ eqToHom (h j).symm := by
    apply over_arrow
    have t := CategoryTheory.Functor.congr_hom e f
    change (forget q A).map (F.map f) = _ at t
    rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp,
      eqToHom_map,eqToHom_map,t]
    simp
    rfl
  choose g w using @r
  let G : D ⥤ Palette A n := {
    obj := y
    map := fun f => g f
    map_id := by
      intro i
      apply (enter q A n).map_injective
      rw [w]
      simp
    map_comp := by
      intro i j k f t
      apply (enter q A n).map_injective
      rw [CategoryTheory.Functor.map_comp,w,w,w]
      simp }
  exact ⟨G,CategoryTheory.Functor.ext h (@w)⟩

theorem injective : Function.Injective (fun G : D ⥤ Palette A n => G ⋙ enter q A n) := by
  intro X Y e
  have h (i : D) : X.obj i = Y.obj i := by
    have t := CategoryTheory.Functor.congr_obj e i
    change (⟨n,fun j => (X.obj i j).weight⟩ : ListObj q A) =
      ⟨n,fun j => (Y.obj i j).weight⟩ at t
    have r : (fun j => (X.obj i j).weight) = fun j => (Y.obj i j).weight := by injection t
    exact funext (fun j => congrArg Color.mk (congrFun r j))
  refine CategoryTheory.Functor.ext h ?_
  intro i j f
  apply (enter q A n).map_injective
  simp only [CategoryTheory.Functor.map_comp,eqToHom_map]
  exact CategoryTheory.Functor.congr_hom e f

theorem fiber :
    IsPullback (nerveMap (enter q A n)) (SSet.stdSimplex.isTerminalObj₀.from _)
      (p q A) (SSet.const (ComposableArrows.mk₀ (⟨n⟩ : Pointed.Size)) : Δ[0] ⟶ _) := by
  apply IsPullback.of_forall_isPullback_app
  intro d
  rw [Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · apply ConcreteCategory.hom_ext
    intro x
    rfl
  · intro x y h
    exact injective q A n h.1
  · intro x t h
    obtain ⟨y,hy⟩ := lift q A n x h
    refine ⟨y,hy,?_⟩
    apply SSet.stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext'
    apply OrderHom.ext
    funext i
    exact Subsingleton.elim (α := Fin 1) _ _

section Actions
variable {m k : ℕ}

/-- The functor classified by any admitted base arrow. -/
def along (A : Type) [AddCommGroup A] {n m : ℕ} (f : Based n m) :
    Palette A n ⥤ Palette A m where
  obj x j := ⟨push f (fun i => (x i).weight) j⟩
  map u j :=
    ⟨push f (fun i => (u i).label) j, monotone f (fun i => Change.le (u i)) j⟩
  map_id _ := funext fun j => Change.ext (congrFun (push_zero f) j)
  map_comp u v := funext fun j => Change.ext
    (congrFun (push_add f (fun i => (u i).label) (fun i => (v i).label)) j)

variable {q A n}

/-- The chosen lifts intertwine the actual arrow maps, also on noninvertible
vertical morphisms. -/
def lifts {f : Based n m} (h : Allowed q f) :
    enter q A n ⟶ along A f ⋙ enter q A m where
  app x := RSTT.FinLifts.lift ((enter q A n).obj x) (f := f) h
  naturality := by
    intro x y u
    apply Op.ext
    · exact (Based.left f).trans (Based.right f).symm
    · let z := push f (fun i => (u i).label)
      change z + (0 : Labels A m) = push (.id m) (0 : Labels A m) + z
      rw [add_zero, push_zero, zero_add]

theorem induced {f : Based n m} (h : Allowed q f) (x : Palette A n) :
    HigherToposTheory.IsCocartesianEdge (p q A)
      (HigherToposTheory.NerveSimplices.edge ((lifts h).app x)) :=
  RSTT.FinLifts.lifts ((enter q A n).obj x) (f := f) h

theorem selects (j : Fin n) (x : Palette A n) :
    (along A (FinGeometry.projection j)).obj x 0 = x j :=
  congrArg Color.mk (projection_action j (fun i => (x i).weight))

theorem selects_label (j : Fin n) {x y : Palette A n} (u : x ⟶ y) :
    ((along A (FinGeometry.projection j)).map u 0).label = (u j).label :=
  projection_action j (fun i => (u i).label)

theorem fold_color (x : Palette A 2) :
    ((along A fold).obj x 0).weight = (x 0).weight + (x 1).weight :=
  fold_action (fun i => (x i).weight)

theorem fold_label {x y : Palette A 2} (u : x ⟶ y) :
    ((along A fold).map u 0).label = (u 0).label + (u 1).label :=
  fold_action (fun i => (u i).label)

theorem moved :
    let x : Palette (ZMod 2) 2 := fun _ => ⟨0⟩
    let u : x ⟶ x := fun i => ⟨generator i, le_rfl⟩
    (fun i => ((along (ZMod 2) swap).map u i).label) ≠ fun i => (u i).label :=
  FinGeometry.moved

/-- The old groupoid fiber is the full subcategory on the zero tuple. -/
def zeroTuple (A : Type) [AddCommGroup A] (n : ℕ) : Deloop A n ⥤ Palette A n where
  obj _ _ := ⟨0⟩
  map u i := ⟨(show Autom A n from u).toAdd i, le_rfl⟩
  map_id _ := rfl
  map_comp _ _ := funext fun _ => Change.ext (add_comm _ _)

/-- The entire hom of the zero tuple is recovered, including every
nonidentity loop from the groupoid experiment. -/
def full (A : Type) [AddCommGroup A] (n : ℕ) : (zeroTuple A n).FullyFaithful where
  preimage u := Multiplicative.ofAdd (fun i => (u i).label)
  map_preimage u := by funext i; exact Change.ext rfl
  preimage_map u := rfl

/-- All base maps give strictly commutative squares on the zero tuples. -/
theorem along_zero (f : Based n m) :
    zeroTuple A n ⋙ along A f = coefMap A f ⋙ zeroTuple A m := by
  have e (x : Deloop A n) :
      (zeroTuple A n ⋙ along A f).obj x = (coefMap A f ⋙ zeroTuple A m).obj x := by
    funext j
    exact congrArg Color.mk (congrFun (push_zero (A := ℤ) f) j)
  refine CategoryTheory.Functor.ext e ?_
  intro x y u
  have eq_label {x y : Palette A m} (h : x = y) (j : Fin m) :
      (eqToHom h j).label = 0 := by subst y; rfl
  funext j
  apply Change.ext
  change _ = (eqToHom (e x) j).label +
    ((((coefMap A f ⋙ zeroTuple A m).map u) j).label + (eqToHom (e y).symm j).label)
  rw [eq_label,eq_label,add_zero,zero_add]
  rfl

end Actions

end Palette
end
end RSTT.FinLifts
