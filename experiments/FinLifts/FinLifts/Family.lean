import FinLifts.Colors

/-!
# The diagram of categories and its relation to the previous groupoid example
-/

namespace RSTT.FinLifts.Palette

open CategoryTheory
open ClassifyingDiagram ClassifyingDiagram.FinGeometry Simplicial.Transfer.FinStar
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000

variable {A : Type} [AddCommGroup A] {n m k : ℕ}

theorem eq_label {x y : Palette A m} (h : x = y) (j : Fin m) :
    (eqToHom h j).label = 0 := by subst y; rfl

theorem comp_label {x y z : Palette A m} (a : x ⟶ y) (b : y ⟶ z) (j : Fin m) :
    ((a ≫ b) j).label = (a j).label + (b j).label := rfl

theorem functor_ext {C : Type} [SmallCategory C] {F G : C ⥤ Palette A m}
    (ho : ∀ x j, ((F.obj x) j).weight = ((G.obj x) j).weight)
    (hl : ∀ {x y} (u : x ⟶ y) j, ((F.map u) j).label = ((G.map u) j).label) :
    F = G := by
  have h (x : C) : F.obj x = G.obj x := funext (fun j => congrArg Color.mk (ho x j))
  refine CategoryTheory.Functor.ext h ?_
  intro x y u
  funext j
  apply Change.ext
  rw [comp_label, comp_label, eq_label,eq_label, add_zero,zero_add,hl]

theorem along_id (A : Type) [AddCommGroup A] (n : ℕ) :
    along A (.id n) = 𝟭 _ :=
  functor_ext (fun x => congrFun (push_id (fun i => (x i).weight)))
    (fun u => congrFun (push_id (fun i => (u i).label)))

theorem along_seq (A : Type) [AddCommGroup A] (f : Based n m) (g : Based m k) :
    along A (f.seq g) = along A f ⋙ along A g :=
  functor_ext (fun x => congrFun (push_seq f g (fun i => (x i).weight)))
    (fun u => congrFun (push_seq f g (fun i => (u i).label)))

/-- Sum on objects and sum on decorations define a strict diagram in Cat. -/
def family (A : Type) [AddCommGroup A] : Pointed.Size ⥤ Cat.{0,0} where
  obj s := Cat.of (Palette A s.count)
  map f := (along A f).toCatHom
  map_id s := Cat.ext (along_id A s.count)
  map_comp f g := Cat.ext (along_seq A f g)

/-- The old varying groupoids include into the new varying categories. -/
def inclusion (A : Type) [AddCommGroup A] :
    coefficients A ⋙ Grpd.forgetToCat ⟶ family A where
  app s := (zeroTuple A s.count).toCatHom
  naturality _ _ f := Cat.ext (along_zero (A := A) f).symm

abbrev Gr (A : Type) [AddCommGroup A] := Grothendieck (family A)

def unpack (x : Gr A) : ListObj True A :=
  (enter True A x.base.count).obj x.fiber

def unpackArrow {x y : Gr A} (u : x ⟶ y) : Op (unpack x) (unpack y) :=
  ⟨u.base, fun j => (u.fiber j).label, .inl trivial, fun j => Change.le (u.fiber j)⟩

/-- The Grothendieck construction recovers the all-arrows category of operators. -/
def compare (A : Type) [AddCommGroup A] : Gr A ⥤ ListObj True A where
  obj := unpack
  map := unpackArrow
  map_id x := by
    refine Op.ext rfl ?_
    funext j
    change ((𝟙 x : Grothendieck.Hom x x).fiber j).label = 0
    rw [Grothendieck.id_fiber]
    exact eq_label _ _
  map_comp u v := by
    refine Op.ext rfl ?_
    funext j
    change ((u ≫ v).fiber j).label = _
    rw [Grothendieck.comp_fiber]
    rw [comp_label,eq_label,zero_add]
    rfl

theorem over :
    compare A ⋙ forget True A = Grothendieck.forget (family A) := rfl

def comparisonFull (A : Type) [AddCommGroup A] : (compare A).FullyFaithful where
  preimage {x y} u :=
    (⟨u.base,fun j => ⟨u.label j,u.bound j⟩⟩ : Grothendieck.Hom x y)
  map_preimage u := Op.ext rfl rfl
  preimage_map u := by
    apply Grothendieck.ext _ _ rfl
    rw [eqToHom_refl, Category.id_comp]

theorem comparison_surjective :
    Function.Surjective (compare A).obj :=
  fun X => ⟨(⟨⟨X.arity⟩,fun i => ⟨X.color i⟩⟩ : Gr A),rfl⟩

/-- The Grothendieck transport maps to the specified cocartesian lift. -/
theorem canonical {x : Gr A} {y : Pointed.Size} (f : x.base ⟶ y) :
    (compare A).map (x.toTransport f) =
      RSTT.FinLifts.lift (unpack x) (f := f) (.inl trivial) := Op.ext rfl rfl

end
end RSTT.FinLifts.Palette
