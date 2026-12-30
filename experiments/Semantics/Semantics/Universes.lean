import Foundation.RSTT.Models.Shapes
import Foundation.RSTT.Models.Chain
import Foundation.RSTT.Simplicial.Comparison

/-!
# Sizes of set-valued extension families

The schematic operation uses ordinary Lean families. The optional coding
interface separates the size of a name from the size of the fiber it names.
The comparisons below are external inverse maps between Lean types.
-/

namespace Semantics.Universes

structure Iso.{u,v} (A : Type u) (B : Type v) where
  toFun : A → B
  invFun : B → A
  left : ∀ a, invFun (toFun a) = a
  right : ∀ b, toFun (invFun b) = b

structure Codes.{c,u} where
  Code : Type c
  El : Code → Type u

/-- Each Lean type at level `u` is its own name in the next level. -/
def types.{u} : Codes.{u+1,u} where
  Code := Type u
  El A := A

universe u v w c d k l r g h

namespace Iso

variable {A : Type u} {B : Type v} {C : Type w}

def refl (A : Type u) : Iso A A := ⟨id, id, fun _ => rfl, fun _ => rfl⟩

def symm (e : Iso A B) : Iso B A := ⟨e.invFun, e.toFun, e.right, e.left⟩

def trans (e : Iso A B) (f : Iso B C) : Iso A C where
  toFun a := f.toFun (e.toFun a)
  invFun c := e.invFun (f.invFun c)
  left a := (congrArg e.invFun (f.left _)).trans (e.left a)
  right c := (congrArg f.toFun (e.right _)).trans (f.right c)

end Iso

variable {K : Type k} {L : Type l} {j : K → L}

/-- A strict boundary condition is a predicate. Its domain can be large. -/
def Extension (j : K → L) (A : L → Type u) (a : (x : K) → A (j x)) :
    Type (max l u) :=
  { b : (y : L) → A y // ∀ x, b (j x) = a x }

/-- Change every fiber, transporting the given boundary along the same maps. -/
def Extension.congr {A : L → Type u} {B : L → Type v}
    (a : (x : K) → A (j x)) (e : ∀ y, Iso (A y) (B y)) :
    Iso (Extension j A a) (Extension j B (fun x => (e (j x)).toFun (a x))) where
  toFun b := ⟨fun y => (e y).toFun (b.val y),
    fun x => congrArg (e (j x)).toFun (b.property x)⟩
  invFun b := ⟨fun y => (e y).invFun (b.val y),
    fun x => (congrArg (e (j x)).invFun (b.property x)).trans ((e (j x)).left _)⟩
  left b := Subtype.ext (funext fun y => (e y).left (b.val y))
  right b := Subtype.ext (funext fun y => (e y).right (b.val y))

/-- A family of names and its partial section, for one fixed shape map. -/
structure Problem (U : Codes.{c,u}) (j : K → L) where
  family : L → U.Code
  boundary : (x : K) → U.El (family (j x))

variable {U : Codes.{c,u}} {V : Codes.{d,v}}

def Problem.Solution (P : Problem U j) : Type (max l u) :=
  Extension j (fun y => U.El (P.family y)) P.boundary

/-- Choose a code once for each problem and supply its two-way decoding.
Closure in one code system is the special case `Formation U U j`. -/
structure Formation (U : Codes.{c,u}) (V : Codes.{d,v}) (j : K → L) where
  code : Problem U j → V.Code
  decode : ∀ P, Iso (V.El (code P)) P.Solution

/-- Arbitrary code and boundary levels disappear from the size of the result. -/
def direct (U : Codes.{c,u}) (j : K → L) : Formation U types.{max l u} j where
  code P := P.Solution
  decode P := Iso.refl P.Solution

section Context

variable {G : Type g} {H : Type h}

def Formation.name (F : Formation U V j) (p : G → Problem U j) : G → V.Code :=
  fun γ => F.code (p γ)

theorem Formation.name_subst (F : Formation U V j) (p : G → Problem U j) (σ : H → G) :
    F.name (p ∘ σ) = F.name p ∘ σ := rfl

/-- A term in the coded family is equivalent to a family of solutions
after any change of the ambient context. The shape remains fixed. -/
def Formation.sections (F : Formation U V j) (p : G → Problem U j) (σ : H → G) :
    Iso ((δ : H) → V.El (F.name p (σ δ))) ((δ : H) → (p (σ δ)).Solution) where
  toFun t δ := (F.decode (p (σ δ))).toFun (t δ)
  invFun b δ := (F.decode (p (σ δ))).invFun (b δ)
  left t := funext fun δ => (F.decode _).left (t δ)
  right b := funext fun δ => (F.decode _).right (b δ)

theorem Formation.sections_subst {D : Type w} (F : Formation U V j)
    (p : G → Problem U j) (σ : H → G) (τ : D → H)
    (t : (δ : H) → V.El (F.name p (σ δ))) :
    (F.sections p (σ ∘ τ)).toFun (fun x => t (τ x)) =
      fun x => (F.sections p σ).toFun t (τ x) := rfl

end Context

section Representative

variable {R : Type r}

/-- Restrict along an explicit representative, then transport along the
right inverse law to recover a dependent section over the original base. -/
def Iso.sections (e : Iso R L) (A : L → Type u) :
    Iso ((x : R) → A (e.toFun x)) ((y : L) → A y) where
  toFun b y := e.right y ▸ b (e.invFun y)
  invFun b x := b (e.toFun x)
  left b := by
    funext x
    have cancel (z : R) (hz : z = x) (hy : e.toFun z = e.toFun x) :
        (hy ▸ b z : A (e.toFun x)) = b x := by cases hz; rfl
    exact cancel _ (e.left x) (e.right _)
  right b := funext fun y => by
    have cancel (z : L) (hz : z = y) : (hz ▸ b z : A y) = b y := by cases hz; rfl
    exact cancel _ (e.right y)

/-- Given a small presentation of the section domain, only its size
and the fiber level enter the bound. No choice of representatives is made. -/
def represented (U : Codes.{c,u}) (j : K → L) (e : Iso R L) :
    Formation U types.{max r u} j where
  code P :=
    let A := fun y => U.El (P.family y)
    { b : (x : R) → A (e.toFun x) // ∀ k, (e.sections A).toFun b (j k) = P.boundary k }
  decode P :=
    let s := e.sections (fun y => U.El (P.family y))
    { toFun := fun b => ⟨s.toFun b.val, b.property⟩
      invFun := fun b => ⟨s.invFun b.val, fun k =>
        (congrFun (s.right b.val) (j k)).trans (b.property k)⟩
      left := fun b => Subtype.ext (s.left b.val)
      right := fun b => Subtype.ext (s.right b.val) }

end Representative

/- The three-element interval gives a concrete small presentation
   of an artificially lifted domain. The construction needs the
   displayed inverse maps even for this simple example. -/
namespace Horn

open RSTT RSTT.Interpretation RSTT.Simplicial

def Face := { x // (chain 1).Contains horn₂₁ x }
def Triangle := { x // (chain 1).Contains (simplex 2) x }

def inclusion (x : Face) : ULift.{1} Triangle :=
  .up ⟨x.1, (chain_models 1).inclusion horn₂₁InSimplex x.2⟩

def small : Iso Triangle (ULift.{1} Triangle) :=
  ⟨ULift.up, ULift.down, fun _ => rfl, fun _ => rfl⟩

def large : Formation types.{0} types.{1} inclusion := direct types inclusion
def reduced : Formation types.{0} types.{0} inclusion := represented types inclusion small

/-- Both names decode to sections of the very same family with the same boundary. -/
def compare (P : Problem types.{0} inclusion) :
    Iso (large.code P) (reduced.code P) :=
  (large.decode P).trans (reduced.decode P).symm

end Horn

end Semantics.Universes
