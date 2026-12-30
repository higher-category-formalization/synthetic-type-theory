import Foundation.RSTT.Ordinary.Derived.Exchange
import Foundation.RSTT.Ordinary.Derived.Maps

/-!
# Internal maps and judgmental inverses for Theorem 4.1

The open-term construction commutes with ordinary substitution.
Abstracting over a fresh section gives maps in the object language.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S} {n m l : Nat} {B : Base T n} {Γ : Ctx S n m}
  {I : Cube S} {φ ψ : Shape I} {X : Ty S n m} {Y : Ty S (n+1) (m+1)}
  {a : Tm S (n+1) m} {f g : Tm S n m}

theorem Tm.openSection_sub (f : Tm S n m) (σ : TSub S n m l) :
    f.openSection.sub (TSub.ps .weaken σ) = (f.sub σ).openSection := by
  simp only [openSection, sub, mixed]

theorem Tm.toPi_sub (f : Tm S n m) (ψ : Shape I) (σ : TSub S n m l) :
    (f.toPi ψ).sub σ = (f.sub σ).toPi ψ := by
  simp only [toPi, sub, TSub.ps_lift, expand_sub, openSection_sub]

theorem Tm.toExt_sub (g : Tm S n m) (ψ : Shape I) (σ : TSub S n m l) :
    (g.toExt ψ).sub σ = (g.sub σ).toExt ψ := by
  simp only [toExt, sub, ← TSub.ps_lift, openSection_sub, expand_sub]

def Tm.toPiMap (ψ : Shape I) : Tm S n m := .lam ((Tm.var 0).toPi ψ)
def Tm.toExtMap (ψ : Shape I) : Tm S n m := .lam ((Tm.var 0).toExt ψ)

/-- A pair of object terms with judgmental inverse equations. -/
structure JudgmentalIso (B : Base T n) (Γ : Ctx S n m) (L R : Ty S n m)
    (f g : Tm S n m) where
  forward : HasType B Γ f (.arrow L R)
  backward : HasType B Γ g (.arrow R L)
  left : TmEq B Γ (.compose g f) .identity (.arrow L L)
  right : TmEq B Γ (.compose f g) .identity (.arrow R R)

namespace Exchange

variable (h : Exchange B Γ φ ψ X Y a) {W : Ty S n m}

include h

def weaken (w : WFContext B (Γ.snoc W)) :
    Exchange B (Γ.snoc W) φ ψ (X.sub TSub.shift)
      (Y.sub (TSub.lift TSub.shift)) (a.sub TSub.shift) := by
  have p := (h.left.weaken w)
  simp only [Judgment.sub, Ty.extPi, Ty.sub, ← Ty.mixed] at p
  exact ⟨h.inclusion, h.domain.weaken w, p.openExt.family.openPi.2, p.openExt.boundary⟩

def forwardMapBody :
    HasType B (Γ.snoc (.extPi φ ψ X Y a)) ((Tm.var 0).toPi ψ)
      ((Ty.piExt φ ψ X Y a).sub TSub.shift) := by
  let w := Derivation.snoc h.leftData.ctx h.left
  have v : HasType B _ (.var 0) ((Ty.extPi φ ψ X Y a).sub TSub.shift) := .var w 0
  simp only [Ty.extPi, Ty.sub, ← Ty.mixed] at v
  simp only [Ty.piExt, Ty.sub, TSub.ps_lift, Tm.expand_sub]
  exact (h.weaken w).forward v

def backwardMapBody :
    HasType B (Γ.snoc (.piExt φ ψ X Y a)) ((Tm.var 0).toExt ψ)
      ((Ty.extPi φ ψ X Y a).sub TSub.shift) := by
  let w := Derivation.snoc h.leftData.ctx h.right
  have v : HasType B _ (.var 0) ((Ty.piExt φ ψ X Y a).sub TSub.shift) := .var w 0
  simp only [Ty.piExt, Ty.sub, TSub.ps_lift, Tm.expand_sub] at v
  simp only [Ty.extPi, Ty.sub, ← Ty.mixed]
  exact (h.weaken w).backward v

def forwardMap : HasType B Γ (.toPiMap ψ)
    (.arrow (.extPi φ ψ X Y a) (.piExt φ ψ X Y a)) :=
  .lam h.left h.forwardMapBody

def backwardMap : HasType B Γ (.toExtMap ψ)
    (.arrow (.piExt φ ψ X Y a) (.extPi φ ψ X Y a)) :=
  .lam h.right h.backwardMapBody

def forwardBeta (u : HasType B Γ f (.extPi φ ψ X Y a)) :
    TmEq B Γ (.app (.toPiMap ψ) f) (f.toPi ψ) (.piExt φ ψ X Y a) := by
  have e := Derivation.piBeta h.left h.forwardMapBody u
  rw [Tm.toPi_sub, Ty.drop_inst] at e
  exact e

def backwardBeta (v : HasType B Γ g (.piExt φ ψ X Y a)) :
    TmEq B Γ (.app (.toExtMap ψ) g) (g.toExt ψ) (.extPi φ ψ X Y a) := by
  have e := Derivation.piBeta h.right h.backwardMapBody v
  rw [Tm.toExt_sub, Ty.drop_inst] at e
  exact e

def leftInverse (u : HasType B Γ f (.extPi φ ψ X Y a)) :
    TmEq B Γ (.app (.toExtMap ψ) (.app (.toPiMap ψ) f)) f (.extPi φ ψ X Y a) := by
  have e := (Derivation.refl h.backwardMap).appCongr (h.forwardBeta u)
  rw [Ty.drop_inst] at e
  exact .trans e (.trans (h.backwardBeta (h.forward u)) (h.backwardForward u))

def rightInverse (v : HasType B Γ g (.piExt φ ψ X Y a)) :
    TmEq B Γ (.app (.toPiMap ψ) (.app (.toExtMap ψ) g)) g (.piExt φ ψ X Y a) := by
  have e := (Derivation.refl h.forwardMap).appCongr (h.backwardBeta v)
  rw [Ty.drop_inst] at e
  exact .trans e (.trans (h.forwardBeta (h.backward v)) (h.forwardBackward v))

/-- RS v5 Thm. 4.1, schematic in the data of formation. -/
def iso : JudgmentalIso B Γ (.extPi φ ψ X Y a) (.piExt φ ψ X Y a)
    (.toPiMap ψ) (.toExtMap ψ) where
  forward := h.forwardMap
  backward := h.backwardMap
  left := by
    let w := Derivation.snoc h.leftData.ctx h.left
    have x : HasType B _ (.var 0) ((Ty.extPi φ ψ X Y a).sub TSub.shift) := .var w 0
    refine .lamEq h.left ?_
    simp only [Ty.extPi, Ty.sub, ← Ty.mixed] at x ⊢
    exact (h.weaken w).leftInverse x
  right := by
    let w := Derivation.snoc h.leftData.ctx h.right
    have x : HasType B _ (.var 0) ((Ty.piExt φ ψ X Y a).sub TSub.shift) := .var w 0
    refine .lamEq h.right ?_
    simp only [Ty.piExt, Ty.sub, TSub.ps_lift, Tm.expand_sub] at x ⊢
    exact (h.weaken w).rightInverse x

end Exchange

end RSTT.Ordinary
