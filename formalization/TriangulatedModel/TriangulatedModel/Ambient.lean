import TriangulatedModel.SmallClosure

/-!
# A small relative embedding

Embed a family in the cofree diagram of its optional fiber elements.
The coordinates are indexed by all arrows out of the current site
object and need not agree with one another. Extension against a mono
fills the missing coordinates with none. Given a small fibrant model
under a weak equivalence this upgrades it to a small replacement
under a trivial cofibration.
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


namespace Universe.Ambient

attribute [local semireducible] SimplexCategory.Hom

section Raw

variable {E B A D : Raw.{u+1}} (p : E ⟶ B) {I J : Site}

structure Val (p : E ⟶ B) (I : Site) where
  base : B.obj I
  coord : ∀ J, (I ⟶ J) → Option (E.obj J)
  good : ∀ J (f : I ⟶ J) x, coord J f = some x → p.app J x = B.map f base

def res (f : I ⟶ J) (a : Val p I) : Val p J where
  base := B.map f a.base
  coord K g := a.coord K (f ≫ g)
  good K g x h := (a.good K _ x h).trans (ConcreteCategory.congr_hom (B.map_comp f g) a.base)

@[ext] theorem Val.ext {p : E ⟶ B} {x y : Val p I} (h : x.base = y.base)
    (h' : x.coord = y.coord) : x = y := by
  cases x; cases y; cases h; cases h'; rfl

def object : Raw.{u+1} where
  obj := Val p
  map f := ↾res p f
  map_id I := by
    apply ConcreteCategory.hom_ext
    intro x
    refine Val.ext ?_ rfl
    exact ConcreteCategory.congr_hom (B.map_id I) (show Val p I from x).base
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    refine Val.ext ?_ rfl
    exact ConcreteCategory.congr_hom (B.map_comp f g) (show Val p _ from x).base

def proj : object p ⟶ B where
  app I := ↾fun x => x.base
  naturality := by intros; rfl

def into : E ⟶ object p where
  app I := ↾fun x => ⟨p.app I x, fun _ f => some (E.map f x), fun _ f y h => by
    obtain rfl := Option.some.inj h
    exact nat p _ _⟩
  naturality := by
    intro I J f
    apply ConcreteCategory.hom_ext
    intro x
    apply Val.ext (nat p f x)
    funext K g
    exact congrArg some (ConcreteCategory.congr_hom (E.map_comp f g).symm x)

theorem mono : Mono (into p) := by
  rw [NatTrans.mono_iff_mono_app]
  intro I
  rw [mono_iff_injective]
  intro x y h
  have e : E.map (𝟙 I) x = E.map (𝟙 I) y :=
    Option.some.inj (congrArg (fun z : Val p I => z.coord I (𝟙 I)) h)
  rw [E.map_id] at e
  exact e

theorem small (h : Sized p) : Sized (proj p) := by
  intro I y
  have : ∀ J (f : I ⟶ J), Small.{u} (Fiber p (B.map f y)) := fun J f => h J _
  let read : Fiber (proj p) y → ∀ J (f : I ⟶ J), Option (Fiber p (B.map f y)) :=
    fun a J f => match e : a.val.coord J f with
      | none => none
      | some x => some ⟨x,(a.val.good J f x e).trans (congrArg (B.map f) a.property)⟩
  have w (a : Fiber (proj p) y) (J : Site) (f : I ⟶ J) :
      Option.map Subtype.val (read a J f) = a.val.coord J f := by
    unfold read
    split <;> rename_i h <;> exact h.symm
  have opts (α : Type (u+1)) [Small.{u} α] : Small.{u} (Option α) :=
    small_of_injective (Equiv.optionCongr (equivShrink.{u} α)).injective
  have : ∀ J (f : I ⟶ J), Small.{u} (Option (Fiber p (B.map f y))) := fun J f => opts _
  apply small_of_injective (f := read)
  intro x z e
  apply Subtype.ext
  apply Val.ext (x.property.trans z.property.symm)
  funext J f
  rw [← w, ← w, e]

theorem lift (i : A ⟶ D) [hi : Mono i] (a : A ⟶ object p) (b : D ⟶ B)
    (e : a ≫ proj p = i ≫ b) : ∃ t : D ⟶ object p, i ≫ t = a ∧ t ≫ proj p = b := by
  classical
  let get (J : Site) (z : D.obj J) : Option (E.obj J) :=
    if hz : ∃ x, i.app J x = z then (a.app J hz.choose).coord J (𝟙 J) else none
  have law (J : Site) (x : A.obj J) : get J (i.app J x) = (a.app J x).coord J (𝟙 J) := by
    have hx : ∃ y, i.app J y = i.app J x := ⟨x,rfl⟩
    have hx' : hx.choose = x :=
      (mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app i).mp hi J) hx.choose_spec
    unfold get
    rw [dite_eq_left hx,hx']
  have ok (J : Site) (z : D.obj J) (x : E.obj J) (hx : get J z = some x) :
      p.app J x = b.app J z := by
    by_cases hz : ∃ y, i.app J y = z
    · obtain ⟨y,rfl⟩ := hz
      rw [law] at hx
      have t := (a.app J y).good J (𝟙 J) x hx
      rw [B.map_id] at t
      exact t.trans (ConcreteCategory.congr_hom (NatTrans.congr_app e J) y)
    · unfold get at hx
      rw [dite_eq_right hz] at hx
      contradiction
  let t : D ⟶ object p :=
    { app := fun I => ↾fun y => ⟨b.app I y,fun J f => get J (D.map f y),
        fun J f x hx => (ok J _ _ hx).trans (nat b f y)⟩
      naturality := by
        intro I J f
        apply ConcreteCategory.hom_ext
        intro y
        apply Val.ext (nat b f y)
        funext K g
        exact congrArg (get K) (ConcreteCategory.congr_hom (D.map_comp f g).symm y) }
  refine ⟨t,?_,rfl⟩
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  apply Val.ext (ConcreteCategory.congr_hom (NatTrans.congr_app e I).symm x)
  funext J f
  change get J (D.map f (i.app I x)) = _
  rw [← nat i, law,nat a]
  rfl

end Raw

variable {E B : Cubes.{u+1}} (p : E ⟶ B)

def box := diagram.obj (object (raw.map p))

def embed : E ⟶ box p := uncurryEquiv.unitIso.hom.app _ ≫ diagram.map (into (raw.map p))

def display : box p ⟶ B := diagram.map (proj (raw.map p)) ≫ uncurryEquiv.unitIso.inv.app _

theorem square : embed p ≫ display p = p := by
  apply raw.map_injective
  rw [raw.map_comp]
  apply NatTrans.ext
  funext I
  rfl

theorem embed_mono : Mono (embed p) := by
  have := mono (raw.map p)
  unfold embed
  infer_instance

theorem display_small (hp : IsSmall p) : IsSmall (display p) :=
  fun I y => small _ hp I y

theorem display_trivial : trivialFibrations _ (display p) := by
  rw [← cofibrations_rlp]
  intro A D i hi
  have : Mono i := (cof_iff _).mp ((cofibration_iff _).mpr hi)
  constructor
  intro a b sq
  let a' : raw.obj A ⟶ object (raw.map p) := raw.map a ≫ uncurryEquiv.counitIso.hom.app _
  have w : a' ≫ proj (raw.map p) = raw.map i ≫ raw.map b := by
    apply NatTrans.ext
    funext I
    exact NatTrans.congr_app (congrArg raw.map sq.w) I
  obtain ⟨t,l,r⟩ := lift _ (raw.map i) a' (raw.map b) w
  let t' : D ⟶ box p := uncurryEquiv.unitIso.hom.app _ ≫ diagram.map t
  refine CommSq.HasLift.mk' ⟨t',?_,?_⟩
  · apply raw.map_injective
    apply NatTrans.ext
    funext I
    exact NatTrans.congr_app l I
  · apply raw.map_injective
    apply NatTrans.ext
    funext I
    exact NatTrans.congr_app r I

theorem upgrade (hp : IsSmall p)
    (h : ∃ (Y : Cubes.{u+1}) (q : Y ⟶ B) (j : E ⟶ Y),
      j ≫ q = p ∧ IsSmall q ∧ Fibration q ∧ WeakEquivalence j) :
    ∃ (Y : Cubes.{u+1}) (q : Y ⟶ B) (j : E ⟶ Y),
      j ≫ q = p ∧ IsSmall q ∧ Fibration q ∧ trivialCofibrations _ j := by
  obtain ⟨Y,q,j,w,hq,fq,hj⟩ := h
  obtain ⟨f,t⟩ := (mem_trivialFibrations_iff _).mp (display_trivial j)
  have : WeakEquivalence (embed j) := weakEquivalence_of_postcomp_of_fac (square j)
  exact ⟨_, display j ≫ q,embed j,(Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ q) (square j)).trans w),small_comp hq (display_small j (small_left w hp)),
    inferInstance,(mem_trivialCofibrations_iff _).mpr ⟨(cof_iff _).mpr (embed_mono j),this⟩⟩

end Universe.Ambient
end RSTT.Triangulated
