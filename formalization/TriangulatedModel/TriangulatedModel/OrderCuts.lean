import TriangulatedModel.OrderNerve

/-!
# Splitting a finite poset along two interval coordinates

The locus where the coordinates are comparable is the union of
the nerves of the two weak inequalities. The intersection is the
nerve of their common locus. Each inclusion is a monomorphism.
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


namespace Simplicial

private theorem union_square {K L M N : Type u} {a : K ⟶ L} {b : K ⟶ M}
    {c : L ⟶ N} {d : M ⟶ N} (w : a ≫ c = b ≫ d) (hc : Function.Injective c)
    (hd : Function.Injective d) (cover : ∀ n, (∃ l, c l = n) ∨ ∃ m, d m = n)
    (meet : ∀ l m, c l = d m → ∃ k, a k = l ∧ b k = m) :
    IsPushout a b c d := by
  refine IsPushout.mk' w ?_ ?_
  · intro T m n h e
    apply ConcreteCategory.hom_ext
    intro x
    rcases cover x with ⟨l,rfl⟩ | ⟨r,rfl⟩
    · exact ConcreteCategory.congr_hom h l
    · exact ConcreteCategory.congr_hom e r
  · intro T l m h
    have ex (x : N) : ∃ t : T, (∀ y, c y = x → t = l y) ∧ (∀ y, d y = x → t = m y) := by
      rcases cover x with ⟨u,rfl⟩ | ⟨v,rfl⟩
      · refine ⟨l u,fun y e => congrArg l (hc e).symm,?_⟩
        intro y e
        obtain ⟨k,rfl,rfl⟩ := meet _ _ e.symm
        exact ConcreteCategory.congr_hom h k
      · refine ⟨m v,?_,fun y e => congrArg m (hd e).symm⟩
        intro y e
        obtain ⟨k,rfl,rfl⟩ := meet _ _ e
        exact ConcreteCategory.congr_hom h.symm k
    exact ⟨↾fun x => (ex x).choose,ConcreteCategory.hom_ext _ _ (fun _ => (ex _).choose_spec.1 _ rfl),
      ConcreteCategory.hom_ext _ _ (fun _ => (ex _).choose_spec.2 _ rfl)⟩

variable {α : Type} [PartialOrder α] (i j : α →o Fin 2)

abbrev Piece := {x : α // i x ≤ j x}
abbrev Common := {x : α // i x ≤ j x ∧ j x ≤ i x}

def left : Common i j →o Piece i j :=
  ⟨fun x => ⟨x.val,x.property.1⟩,fun _ _ h => h⟩
def right : Common i j →o Piece j i :=
  ⟨fun x => ⟨x.val,x.property.2⟩,fun _ _ h => h⟩

theorem left_mono : Mono (post.{u} (left i j)) :=
  post_mono _ (fun _ _ e => Subtype.ext (congrArg (fun y : Piece i j => y.val) e))

theorem right_mono : Mono (post.{u} (right i j)) :=
  post_mono _ (fun _ _ e => Subtype.ext (congrArg (fun y : Piece j i => y.val) e))

abbrev Part (P : Shape) := {v : P.points →o α // i.comp v ≤ j.comp v ∨ j.comp v ≤ i.comp v}

def union : Cubes.{u} where
  obj P := (Functor.const _).obj (ULift.{u} (Part i j P.unop))
  map {P Q} f :=
    { app := fun d => ↾fun v => ⟨v.down.val.comp f.unop,
        v.down.property.imp (fun h x => h ((show Q.unop.points →o P.unop.points from f.unop) x)) (fun h x => h ((show Q.unop.points →o P.unop.points from f.unop) x))⟩
      naturality := by intros; rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

def incl : union.{u} i j ⟶ nerve α where
  app _ := { app := fun _ => ↾fun z => ⟨z.down.val⟩, naturality := by intros; rfl }
  naturality := by intros; rfl

instance incl_mono : Mono (incl.{u} i j) := by
  rw [NatTrans.mono_iff_mono_app]
  intro P
  rw [NatTrans.mono_iff_mono_app]
  intro d
  rw [mono_iff_injective]
  exact fun _ _ e => ULift.ext (Subtype.ext (congrArg ULift.down e))

theorem covers : Covers (incl.{u} i j) (post i) (post j) := by
  intro P d x
  constructor
  · rintro ⟨y,rfl⟩
    exact y.down.property
  · intro h
    exact ⟨⟨x.down,h⟩,rfl⟩

def enter : nerve.{u} (Piece i j) ⟶ union i j where
  app _ :=
    { app := fun _ => ↾fun z =>
        ⟨⟨fun x => (z.down x).val,fun _ _ h => z.down.monotone h⟩,Or.inl fun x => (z.down x).property⟩
      naturality := by intros; rfl }
  naturality := by intros; rfl

def other : nerve.{u} (Piece j i) ⟶ union i j where
  app _ :=
    { app := fun _ => ↾fun z =>
        ⟨⟨fun x => (z.down x).val,fun _ _ h => z.down.monotone h⟩,Or.inr fun x => (z.down x).property⟩
      naturality := by intros; rfl }
  naturality := by intros; rfl

theorem union_pushout :
    IsPushout (post (left i j)) (post (right i j)) (enter.{u} i j) (other i j) := by
  apply IsPushout.of_forall_isPushout_app
  intro P
  apply IsPushout.of_forall_isPushout_app
  intro d
  refine union_square rfl ?_ ?_ ?_ ?_
  · intro x y h
    apply ULift.ext
    apply OrderHom.ext
    funext p
    exact Subtype.ext (congrArg (fun z : ULift.{u} (Part i j P.unop) => z.down.val p) h)
  · intro x y h
    apply ULift.ext
    apply OrderHom.ext
    funext p
    exact Subtype.ext (congrArg (fun z : ULift.{u} (Part i j P.unop) => z.down.val p) h)
  · intro x
    rcases x.down.property with h|h
    · exact .inl ⟨⟨⟨fun p => ⟨x.down.val p,h p⟩,fun _ _ e => x.down.val.monotone e⟩⟩,rfl⟩
    · exact .inr ⟨⟨⟨fun p => ⟨x.down.val p,h p⟩,fun _ _ e => x.down.val.monotone e⟩⟩,rfl⟩
  · intro x y h
    have eq (p : P.unop.points) : (x.down p).val = (y.down p).val :=
      congrArg (fun z : ULift.{u} (Part i j P.unop) => z.down.val p) h
    let v : P.unop.points →o Common i j :=
      ⟨fun p => ⟨(x.down p).val,(x.down p).property,by rw [eq]; exact (y.down p).property⟩,
        fun _ _ e => x.down.monotone e⟩
    refine ⟨⟨v⟩,rfl,?_⟩
    apply ULift.ext
    apply OrderHom.ext
    funext p
    exact Subtype.ext (eq p)

end Simplicial
end RSTT.Triangulated
