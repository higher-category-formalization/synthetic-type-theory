import Parameters.Change

/-!
# Open type and family parameters in sets

A display can be interpreted by an arbitrary family. A choice of a name
for each member in a given Tarski family is additional structure.
-/

namespace Parameters

universe u v w k l c d

structure Open where
  base : Type u
  family : base → Type v

def Open.along (F : Open.{u,v}) {X : Type w} (a : X → F.base) : Open.{w,v} :=
  ⟨X, F.family ∘ a⟩

theorem Open.along_comp (F : Open.{u,v}) {X : Type w} {Y : Type k}
    (a : X → F.base) (b : Y → X) :
    (F.along a).along b = F.along (a ∘ b) := rfl

theorem Open.compare (F : Open.{u,v}) {X : Type w} {a b : X → F.base}
    (h : ∀ x, a x = b x) : F.along a = F.along b :=
  congrArg (fun t => F.along t) (funext h)

/-- Semantic type of the open dependent identity. -/
def Open.identity (F : Open.{u,v}) : (a : F.base) → F.family a → F.family a :=
  fun _ x => x

theorem Open.identity_sub (F : Open.{u,v}) {X : Type w} (σ : X → F.base) :
    (F.along σ).identity = fun x => F.identity (σ x) := rfl

structure Tarski.{a,b} extends Open.{a,b} where
  unitCode : base
  decodeUnit : family unitCode = PUnit.{b+1}

def types : Tarski.{u+1,u} := ⟨⟨Type u, id⟩, PUnit, rfl⟩

/-- Classify up to isomorphism of fibers. This supplies no strict type equality. -/
structure Classification (F : Open.{u,v}) (U : Tarski.{c,w}) where
  name : F.base → U.base
  decode : ∀ x, Iso (F.family x) (U.family (name x))

def Open.direct (F : Open.{u,v}) : Classification F types.{v} where
  name := F.family
  decode _ := ⟨id, id, fun _ => rfl, fun _ => rfl⟩

namespace Classification

variable {F : Open.{u,v}} {U : Tarski.{c,w}} {X : Type k} {Y : Type l}

def along (q : Classification F U) (a : X → F.base) : Classification (F.along a) U :=
  ⟨q.name ∘ a, fun x => q.decode (a x)⟩

theorem along_comp (q : Classification F U) (a : X → F.base) (b : Y → X) :
    (q.along a).along b = q.along (a ∘ b) := rfl

def sections (q : Classification F U) :
    Iso ((x : F.base) → F.family x) ((x : F.base) → U.family (q.name x)) where
  forward f x := (q.decode x).forward (f x)
  backward f x := (q.decode x).backward (f x)
  left f := funext fun x => (q.decode x).left (f x)
  right f := funext fun x => (q.decode x).right (f x)

/-- The decoded map restricts the very same sections after naming. -/
def square (q : Classification F U) (j : X → F.base) :
    Square (restrict j F.family) (restrict j (U.family ∘ q.name)) where
  source := q.sections
  target := (q.along j).sections
  commute _ := rfl

theorem restriction (q : Classification F U) (j : X → F.base) :
    IsEquiv (restrict j F.family) ↔ IsEquiv (restrict j (U.family ∘ q.name)) :=
  (q.square j).isEquiv

end Classification

/-- A small class of codes with the required computation can be incomplete. -/
def tiny : Tarski.{0,0} := ⟨⟨Unit, fun _ => PUnit⟩, (), rfl⟩

def flag : Open.{0,0} := ⟨Unit, fun _ => Bool⟩

theorem unclassified : Classification flag tiny → False := by
  intro q
  let e : Iso Bool PUnit.{1} := q.decode ()
  have no : false = true :=
    (e.left false).symm.trans ((congrArg e.backward (Subsingleton.elim _ _)).trans (e.left true))
  cases no

end Parameters
