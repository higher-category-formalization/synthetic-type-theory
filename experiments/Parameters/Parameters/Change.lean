/-!
# Transport of strict fibers

All sizes of a map, its replacement and the boundary parameters can differ.
These are set-level statements. The identity in a fiber is Lean equality.
-/

namespace Parameters

universe u v w z g h

structure Iso (X : Type u) (Y : Type v) where
  forward : X → Y
  backward : Y → X
  left : ∀ x, backward (forward x) = x
  right : ∀ y, forward (backward y) = y

variable {X : Type u} {Y : Type v} {X' : Type w} {Y' : Type z}

def Iso.symm (i : Iso X Y) : Iso Y X := ⟨i.backward, i.forward, i.right, i.left⟩

def Iso.comp (j : Iso Y X') (i : Iso X Y) : Iso X X' where
  forward x := j.forward (i.forward x)
  backward z := i.backward (j.backward z)
  left x := (congrArg i.backward (j.left (i.forward x))).trans (i.left x)
  right z := (congrArg j.forward (i.right (j.backward z))).trans (j.right z)

def Iso.lift.{a,b} (A : Type a) : Iso A (ULift.{b} A) :=
  ⟨ULift.up, ULift.down, fun _ => rfl, fun _ => rfl⟩

def Contr (A : Type u) : Prop := ∃ a : A, ∀ x, a = x

theorem Iso.contr (i : Iso X Y) (c : Contr X) : Contr Y :=
  let ⟨x, h⟩ := c
  ⟨i.forward x, fun y => (congrArg i.forward (h (i.backward y))).trans (i.right y)⟩

def Fiber (f : X → Y) (y : Y) := { x : X // f x = y }
def IsEquiv (f : X → Y) : Prop := ∀ y, Contr (Fiber f y)

/-- A commuting square with both horizontal maps invertible. -/
structure Square (f : X → Y) (g : X' → Y') where
  source : Iso X X'
  target : Iso Y Y'
  commute : ∀ x, g (source.forward x) = target.forward (f x)

namespace Square

variable {f : X → Y} {g : X' → Y'}

theorem reverse (s : Square f g) (x : X') :
    f (s.source.backward x) = s.target.backward (g x) := by
  rw [← s.target.left (f _), ← s.commute, s.source.right]

def symm (s : Square f g) : Square g f := ⟨s.source.symm, s.target.symm, s.reverse⟩

/-- Preserve prescribed boundaries in both directions, including the inverse laws. -/
def fiber (s : Square f g) (y : Y) : Iso (Fiber f y) (Fiber g (s.target.forward y)) where
  forward x := ⟨s.source.forward x.val, (s.commute _).trans (congrArg _ x.property)⟩
  backward z := ⟨s.source.backward z.val, (s.reverse _).trans
    ((congrArg s.target.backward z.property).trans (s.target.left y))⟩
  left _ := Subtype.ext (s.source.left _)
  right _ := Subtype.ext (s.source.right _)

theorem preserve (s : Square f g) (hf : IsEquiv f) : IsEquiv g := by
  intro y
  have h := (s.fiber (s.target.backward y)).contr (hf _)
  rw [s.target.right] at h
  exact h

theorem isEquiv (s : Square f g) : IsEquiv f ↔ IsEquiv g :=
  ⟨s.preserve, s.symm.preserve⟩

end Square

variable {K : Type u} {L : Type v} {F : L → Type w}

/-- Restrict a dependent section. The map need not be injective. -/
def restrict (j : K → L) (F : L → Type w) (f : (x : L) → F x) :
    (k : K) → F (j k) := fun k => f (j k)

def Filler (j : K → L) (F : L → Type w) (a : (k : K) → F (j k)) :=
  { f : (x : L) → F x // ∀ k, f (j k) = a k }

def fillerFiber {j : K → L} (a : (k : K) → F (j k)) :
    Iso (Filler j F a) (Fiber (restrict j F) a) where
  forward b := ⟨b.val, funext b.property⟩
  backward b := ⟨b.val, congrFun b.property⟩
  left _ := rfl
  right _ := rfl

def Square.filler {K' : Type g} {L' : Type h} {F' : L' → Type z} {j : K → L} {j' : K' → L'}
    (s : Square (restrict j F) (restrict j' F')) (a : (k : K) → F (j k)) :
    Iso (Filler j F a) (Filler j' F' (s.target.forward a)) :=
  (fillerFiber (F := F') (j := j') _).symm.comp
    ((s.fiber a).comp (fillerFiber (F := F) (j := j) a))

end Parameters
