import Foundation.RSTT.Ordinary.Derived.Identity.Relative

/-!
# RS v5, the canonical map (4.7) and its target total space

The map exists before 4.6. Only the contraction of the second total
space uses 4.6, applied to the pointwise based path spaces.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S} {n m l : Nat}
  {B : Base T n} {Γ : Ctx S n m} {I : Cube S} {φ ψ : Shape I}
  {X : Ty S (n+1) m} {a b e : Tm S (n+1) m} {f g p : Tm S n m}

namespace Relative

def family (φ ψ : Shape I) (X : Ty S (n+1) m) (a : Tm S (n+1) m) (f : Tm S n m) :
    Ty S n (m+1) := .sectionFiber φ ψ (X.fromPoint f.openSection) (.refl a)

/-- Homotopies that restrict to reflexivity, with f and g in the same extension. -/
def homotopy (φ ψ : Shape I) (X : Ty S (n+1) m) (a : Tm S (n+1) m) (f g : Tm S n m) :
    Ty S n m := .ext φ ψ (.path X f.openSection g.openSection) (.refl a)

theorem family_inst (φ ψ : Shape I) (X : Ty S (n+1) m) (a : Tm S (n+1) m) (f g : Tm S n m) :
    (family φ ψ X a f).sub (TSub.one g) = homotopy φ ψ X a f g := by
  rw [family, Ty.sectionFiber_inst, Ty.fromPoint_inst]
  rfl

/-- Specialize 4.3 to Σ y, f(t) = y. The required boundary conversion
is the judgmental boundary equation for f. -/
def basedPair (u : HasType B Γ f (.ext φ ψ X a)) :
    PairExtension B Γ φ ψ X (X.fromPoint f.openSection) a (.refl a) := by
  let h := u.regular.out.openExt
  refine ⟨h, u.openSection.fromPoint, ?_⟩
  rw [Ty.fromPoint_inst]
  exact .conv (.introId h.boundary) (.pathEq (.tyRefl h.boundary.regular.out)
    (.sym (u.openBoundary h.ctx.wf)) (.refl h.boundary))

def constant (ψ : Shape I) (f : Tm S n m) : Tm S n m := .extLam ψ (.refl f.openSection)

def constantTyped (u : HasType B Γ f (.ext φ ψ X a)) :
    HasType B Γ (constant ψ f) ((family φ ψ X a f).sub (TSub.one f)) := by
  let h := (basedPair u).secondData u
  have t := h.form
  rw [Ty.fromPoint_inst] at t
  rw [family_inst]
  exact t.openExt.intro (.introId u.openSection) (.reflEq (u.openBoundary h.ctx.wf))

def happly (φ ψ : Shape I) (X : Ty S (n+1) m) (a : Tm S (n+1) m) (f g : Tm S n m) :
    Tm S n m := .pathMap (.ext φ ψ X a) f (family φ ψ X a f) (constant ψ f) g

/-- RS (4.7). -/
def happlyTyped (u : HasType B Γ f (.ext φ ψ X a)) (v : HasType B Γ g (.ext φ ψ X a)) :
    HasType B Γ (happly φ ψ X a f g)
      ((Ty.path (.ext φ ψ X a) f g).arrow (homotopy φ ψ X a f g)) := by
  rw [← family_inst]
  exact (basedPair u).fiber.pathMap u (constantTyped u) v

def happlyBeta (u : HasType B Γ f (.ext φ ψ X a)) :
    TmEq B Γ (.app (happly φ ψ X a f f) (.refl f)) (constant ψ f) (homotopy φ ψ X a f f) := by
  rw [← family_inst]
  exact (basedPair u).fiber.transportBeta u (constantTyped u)

/-- The only instance of Axiom 4.6 in the proof of 4.8. -/
def premise (φ ψ : Shape I) (X : Ty S (n+1) m) (a : Tm S (n+1) m) (f : Tm S n m) :
    Ty S n m :=
  .relativeFunext φ ψ (PathEnd.left.space X f.openSection) (.pair a (.refl a))

def total (u : HasType B Γ f (.ext φ ψ X a)) (ax : Witness B Γ (premise φ ψ X a f)) :
    Contr B Γ (.sigma (.ext φ ψ X a) (family φ ψ X a f)) :=
  let k := basedPair u
  k.iso.contractRight (k.leftData.contract ax (PathEnd.left.contractible u.openSection))

end Relative

end RSTT.Ordinary
