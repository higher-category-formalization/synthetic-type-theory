import Semantics.Sets
import Semantics.Universes

/-!
# Dependent functions, based J and relative extensionality in sets

The semantic operations take types and inhabitants. In particular a
function over an ordinary type receives an element of that type.
No unrestricted function space over the common value tree is used.
-/

namespace RSTT.Semantics.Typed
open _root_.Semantics.Universes

universe u v g h k l

/-! ## The typed fiber of the CwF of sets -/

section CwF

variable {Γ Δ : Type u} {A : Γ → Type u}

def pack (a : (γ : Γ) → A γ) : sets.At A :=
  ⟨fun γ => ⟨A γ, a γ⟩, rfl⟩

def unpack (a : sets.At A) (γ : Γ) : A γ :=
  cast (congrFun a.property γ) (a.val γ).2

theorem pack_unpack (a : sets.At A) : pack (unpack a) = a := by
  apply Subtype.ext
  funext γ
  have h (z : Element.{u}) (e : z.1 = A γ) : (⟨A γ, cast e z.2⟩ : Element) = z := by
    obtain ⟨T, t⟩ := z
    change T = A γ at e
    subst T
    rfl
  exact h (a.val γ) (congrFun a.property γ)

theorem unpack_pack (a : (γ : Γ) → A γ) : unpack (pack a) = a := rfl

theorem pack_sub (a : (γ : Γ) → A γ) (σ : Δ → Γ) :
    sets.reindex (pack a) σ = pack (A := A ∘ σ) (fun δ => a (σ δ)) := rfl

end CwF

/-! ## Ordinary Π -/

section Pi

variable {Γ : Type g} {Δ : Type h} {A : Γ → Type u} {B : (γ : Γ) → A γ → Type v}

def piType (A : Γ → Type u) (B : (γ : Γ) → A γ → Type v) (γ : Γ) :=
  (x : A γ) → B γ x

def lam (b : (z : Sigma A) → B z.1 z.2) (γ : Γ) : piType A B γ :=
  fun x => b ⟨γ, x⟩

def app (f : (γ : Γ) → piType A B γ) (a : (γ : Γ) → A γ) (γ : Γ) : B γ (a γ) :=
  f γ (a γ)

theorem pi_beta (b : (z : Sigma A) → B z.1 z.2) (a : (γ : Γ) → A γ) :
    app (lam b) a = fun γ => b ⟨γ, a γ⟩ := rfl

theorem pi_eta (f : (γ : Γ) → piType A B γ) :
    lam (A := A) (B := B) (fun z => f z.1 z.2) = f := rfl

def lift (A : Γ → Type u) (σ : Δ → Γ) (z : Sigma (A ∘ σ)) : Sigma A := ⟨σ z.1, z.2⟩

theorem lam_sub (b : (z : Sigma A) → B z.1 z.2) (σ : Δ → Γ) :
    lam (A := A ∘ σ) (B := fun δ => B (σ δ)) (fun z => b (lift A σ z)) =
      (fun δ => lam b (σ δ)) := rfl

theorem app_sub (f : (γ : Γ) → piType A B γ) (a : (γ : Γ) → A γ) (σ : Δ → Γ) :
    app (A := A ∘ σ) (B := fun δ => B (σ δ)) (fun δ => f (σ δ)) (fun δ => a (σ δ)) =
      fun δ => app f a (σ δ) := rfl

end Pi

/-! ## Identity and based elimination -/

/-- Discrete identity. Lift the proof into the same universe as the
carrier, so that it is an ordinary type of the CwF. -/
def Path {X : Type u} (x y : X) := ULift.{u} (PLift (x = y))

namespace Path

variable {X : Type u} {x y : X}

def intro (p : x = y) : Path x y := ⟨⟨p⟩⟩

theorem eq (p : Path x y) : x = y := p.down.down

theorem unique (p q : Path x y) : p = q := by
  obtain ⟨⟨_⟩⟩ := p
  obtain ⟨⟨_⟩⟩ := q
  rfl

def refl (x : X) : Path x x := intro rfl

def J (C : (z : X) → Path x z → Type v) (d : C x (refl x)) (y : X) (q : Path x y) :
    C y q := by
  obtain ⟨⟨h⟩⟩ := q
  cases h
  exact d

theorem beta (C : (z : X) → Path x z → Type v) (d : C x (refl x)) :
    J C d x (refl x) = d := rfl

/-- In sets the input path and motive suffice for a uniquely determined
value. Even the pointwise computation law alone suffices here. -/
theorem determined (C : (z : X) → Path x z → Type v) (d : C x (refl x))
    (f : (z : X) → (p : Path x z) → C z p) (h : f x (refl x) = d) :
    f = J C d := by
  funext z p
  obtain ⟨⟨e⟩⟩ := p
  cases e
  exact h

/-- Compare typed values after an explicit conversion of the motive. -/
theorem congr (C D : (z : X) → Path x z → Type v) (e : C = D)
    (d : C x (refl x)) (d' : D x (refl x))
    (h : cast (congrArg (fun F => F x (refl x)) e) d = d') (q : Path x y) :
    cast (congrArg (fun F => F y q) e) (J C d y q) = J D d' y q := by
  cases e
  cases h
  rfl

end Path

section Based

variable {Γ : Type g} {Δ : Type h} {A : Γ → Type u} {a : (γ : Γ) → A γ}

/-- The two new entries of the motive context, in binder order. -/
def Based (A : Γ → Type u) (a : (γ : Γ) → A γ) :=
  (z : Sigma A) × Path (a z.1) z.2

def liftBased (a : (γ : Γ) → A γ) (σ : Δ → Γ) :
    Based (A ∘ σ) (fun δ => a (σ δ)) → Based A a :=
  fun z => ⟨lift A σ z.1, z.2⟩

def instantiate (b : (γ : Γ) → A γ) (p : (γ : Γ) → Path (a γ) (b γ)) (γ : Γ) :
    Based A a := ⟨⟨γ, b γ⟩, p γ⟩

theorem instantiate_sub (b : (γ : Γ) → A γ) (p : (γ : Γ) → Path (a γ) (b γ)) (σ : Δ → Γ) :
    liftBased a σ ∘ instantiate (A := A ∘ σ) (a := fun δ => a (σ δ))
      (fun δ => b (σ δ)) (fun δ => p (σ δ)) = instantiate (a := a) b p ∘ σ := rfl

def basedJ (C : Based A a → Type v) (d : (γ : Γ) → C ⟨⟨γ, a γ⟩, Path.refl _⟩)
    (b : (γ : Γ) → A γ) (p : (γ : Γ) → Path (a γ) (b γ)) (γ : Γ) :
    C (instantiate (a := a) b p γ) :=
  Path.J (x := a γ) (fun y q => C ⟨⟨γ, y⟩, q⟩) (d γ) (b γ) (p γ)

theorem J_sub (C : Based A a → Type v) (d : (γ : Γ) → C ⟨⟨γ, a γ⟩, Path.refl _⟩)
    (b : (γ : Γ) → A γ) (p : (γ : Γ) → Path (a γ) (b γ)) (σ : Δ → Γ) :
    basedJ (C ∘ liftBased a σ) (fun δ => d (σ δ)) (fun δ => b (σ δ)) (fun δ => p (σ δ)) =
      fun δ => basedJ C d b p (σ δ) := rfl

end Based

/-! ## RS v5 §4.4 in the discrete interpretation -/

structure Contr (X : Type u) where
  center : X
  paths : ∀ x, Path center x

def Contr.along {X : Type u} {Y : Type v} (e : Iso X Y) (c : Contr X) : Contr Y :=
  ⟨e.toFun c.center, fun y =>
    Path.intro ((congrArg e.toFun (c.paths (e.invFun y)).eq).trans (e.right y))⟩

variable {K : Type k} {L : Type l} {j : K → L}
  {F : L → Type u} {a : (x : K) → F (j x)}

/-- RS Axiom 4.6 holds pointwise in sets. The centers already satisfy
every boundary by equality, and Lean function extensionality contracts
the resulting section space. -/
def relative (j : K → L) (a : (x : K) → F (j x)) (c : ∀ y, Contr (F y)) :
    Contr (Extension j F a) :=
  ⟨⟨fun y => (c y).center, fun x => ((c (j x)).paths (a x)).eq⟩,
    fun b => Path.intro (Subtype.ext (funext fun y => ((c y).paths (b.val y)).eq))⟩

/-- Assemble the witnesses into a typed term in a context. -/
def relativeAt {Γ : Type g} (j : K → L) (F : Γ → L → Type u)
    (a : (γ : Γ) → (x : K) → F γ (j x)) (c : ∀ γ y, Contr (F γ y)) :
    (γ : Γ) → Contr (Extension j (F γ) (a γ)) :=
  fun γ => relative (F := F γ) j (a γ) (c γ)

theorem relative_sub {Γ : Type g} {Δ : Type h} (j : K → L)
    (F : Γ → L → Type u) (a : (γ : Γ) → (x : K) → F γ (j x))
    (c : ∀ γ y, Contr (F γ y)) (σ : Δ → Γ) :
    relativeAt j (F ∘ σ) (fun δ => a (σ δ)) (fun δ => c (σ δ)) =
      fun δ => relativeAt j F a c (σ δ) := rfl

/-- The boundary path is reflexivity after changing both endpoints
to the prescribed value using the section laws. -/
def Hom (f g : Extension j F a) :=
  Extension j (fun y => Path (f.val y) (g.val y))
    (fun x => Path.intro ((f.property x).trans (g.property x).symm))

def toHom (f g : Extension j F a) (p : Path f g) : Hom f g :=
  Path.J (x := f) (fun b _ => Hom f b)
    ⟨fun y => Path.refl (f.val y), fun _ => Path.unique ..⟩ g p

/-- The forward map is (4.7) by based J. -/
def relativeIso (f g : Extension j F a) : Iso (Path f g) (Hom f g) where
  toFun := toHom f g
  invFun h := Path.intro (Subtype.ext (funext fun y => (h.val y).eq))
  left _ := Path.unique ..
  right _ := Subtype.ext (funext fun _ => Path.unique ..)

/-- RS 4.10. Equality of the given boundary paths is checked after
transport along the strict boundary equation of the first section. -/
def extendHom (b : (y : L) → F y) (e : (x : K) → Path (a x) (b (j x))) :
    (p : Extension j F a) × Extension j (fun y => Path (p.val y) (b y))
      (fun x => cast (congrArg (fun z => Path z (b (j x))) (p.property x).symm) (e x)) :=
  ⟨⟨b, fun x => (e x).eq.symm⟩, ⟨fun y => Path.refl (b y), fun _ => Path.unique ..⟩⟩

end RSTT.Semantics.Typed
