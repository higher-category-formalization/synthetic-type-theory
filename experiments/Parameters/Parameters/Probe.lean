import ParamTheory.Comparison
import Parameters.Displays

/-!
# Applications of the added rules to non-closed families

All syntactic results are in the pinned A + E experiment, including its
structural metatheorems. The final section interprets just the new display
data in sets and illustrates how to supply an arbitrary family.
-/
namespace Parameters

open RSTT RSTT.Parameter

variable {S : Signature} {T : Theory S} {n m : Nat}
  {B : Base T n} {Γ : Ctx S n m}

def polymorphic (w : WFContext B Γ) (i : Display) :
    HasType B Γ (.lam (.lam (.var 0)))
      (.pi (.domain i) (.pi (.fiber i (.var 0)) (.fiber i (.var 1)))) :=
  let d := Derivation.domainF i w
  let w' := Derivation.snoc w d
  let x := Derivation.fiberF (i := i) (.var w' 0)
  .lam d (.lam x (.var (.snoc w' x) 0))

/-- A code becomes an ordinary argument of a dependent function. Conversion
uses both directions of the judgmental equation for the code for unit. -/
def specialize (w : WFContext B Γ) :
    HasType B Γ (.app (.app (.lam (.lam (.var 0))) .unitCode) .unit) .unit :=
  let f := Derivation.app (polymorphic w .codes) (.unitCode w)
  let x := Derivation.conv (.unit w) (.tySym (.decodeUnit w))
  .conv (.app f x) (.decodeUnit w)

variable {I : Cube S} {ψ : Shape I} {s t : Point S n} {Δ : Ctx S (n+1) m}
  {c x : Tm S (n+1) m}

/-- The actual two decoded fibers can have different raw syntax. -/
def decodeAlong (r : Comparison B ψ s t) (d : HasType (B.over ψ) Δ c (.domain .codes)) :
    TyEq B (Δ.ps (.single s))
      (.fiber .codes (c.ps (.single s))) (.fiber .codes (c.ps (.single t))) :=
  r.fiber (.fiberF d) (r.telescope d.regular.ctx)

/-- Compare a term in a context extended by one more varying decoded fiber.
The comparison requires no separately supplied type or context equation. -/
def underElement {i : Display} (r : Comparison B ψ s t)
    (h : HasType (B.over ψ) Δ c (.domain i)) (d : HasType (B.over ψ) Δ x (.fiber i c)) :
    TmEq B ((Δ.snoc (.fiber i c)).ps (.single s))
      ((x.sub TSub.shift).ps (.single s)) ((x.sub TSub.shift).ps (.single t))
      (((Ty.fiber i c).sub TSub.shift).ps (.single s)) :=
  admissible r.hs r.ht r.p r.q r.e (d.weaken (.snoc h.regular.ctx (.fiberF h)))

/-- A section of *codes* on a shape induces a family admitting the usual
shape product. Any other display can replace the universe. -/
def sections {i : Display} {f : Tm S n m}
    (a : HasType B Γ f (.shapePi ψ (.domain i))) :
    IsType B Γ (.shapePi ψ (.fiber i f.openSection)) :=
  (emptyData a.regular.ctx (.fiberF a.openSection)).form

/- Data for the display constructors. The semantic context is arbitrary.
These operations alone do not interpret whole derivations. -/

universe u v g h

structure Assignment where
  parameter : Nat → Open.{u,v}
  universeData : Tarski.{u,v}

def Assignment.read (a : Assignment.{u,v}) : Display → Open.{u,v}
  | .parameter i => a.parameter i
  | .codes => a.universeData.toOpen

theorem Assignment.compute (a : Assignment.{u,v}) :
    (a.read .codes).family a.universeData.unitCode = PUnit.{v+1} :=
  a.universeData.decodeUnit

theorem Assignment.subst (a : Assignment.{u,v}) (i : Display)
    {G : Type g} {H : Type h} (x : G → (a.read i).base) (σ : H → G) :
    ((a.read i).along x).along σ = (a.read i).along (x ∘ σ) := rfl

/-- Put a display with base and fibers at level u alongside codes at
u + 1. No code for the display itself needs to be provided. -/
def withTypes (F : Nat → Open.{u,u}) : Assignment.{u+1,u} where
  parameter n := ⟨ULift.{u+1} (F n).base, fun x => (F n).family x.down⟩
  universeData := types

theorem readBack (F : Nat → Open.{u,u}) (n : Nat) :
    ((withTypes F).read (.parameter n)).along ULift.up = F n := rfl

end Parameters
