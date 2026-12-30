import Foundation.RSTT.Ordinary.Structural

/-!
# Working with extension types

Generic evaluation and the boundary use the same fresh point under
different hypotheses. The empty shape gives the functions in (2.3).
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S} {n m : Nat} {B : Base T n} {Γ : Ctx S n m}
  {I : Cube S} {φ ψ : Shape I} {F : Ty S (n+1) m}
  {a b c : Tm S (n+1) m} {f g : Tm S n m}

namespace Derivation

def openSection (d : HasType B Γ f (.ext φ ψ F a)) :
    HasType (B.over ψ) (Γ.ps .weaken) f.openSection F :=
  d.openAt d.regular.ctx.wf d.regular.out.openExt.family

def openEq (d : TmEq B Γ f g (.ext φ ψ F a)) :
    TmEq (B.over ψ) (Γ.ps .weaken) f.openSection g.openSection F := by
  let w := d.regular.ctx.wf
  have u := d.rebase (.enter w ψ)
  simp only [Judgment.ps, Ty.ps] at u
  have h := Derivation.evalEq u (.var 0) (genericMember w ψ)
  rw [Ty.point_reopen] at h
  exact h

end Derivation

namespace ExtensionData

variable (h : ExtensionData B Γ φ ψ F a)

def form (h : ExtensionData B Γ φ ψ F a) : IsType B Γ (.ext φ ψ F a) :=
  .extF h.inclusion h.ctx h.family h.boundary

include h

def intro (x : HasType (B.over ψ) (Γ.ps .weaken) b F)
    (r : TmEq (B.over φ) (Γ.ps .weaken) b a F) :
    HasType B Γ (.extLam ψ b) (.ext φ ψ F a) :=
  .extIntro h.inclusion h.ctx h.family h.boundary x r

def congr (e : TmEq (B.over ψ) (Γ.ps .weaken) b c F)
    (r : TmEq (B.over φ) (Γ.ps .weaken) b a F) :
    TmEq B Γ (.extLam ψ b) (.extLam ψ c) (.ext φ ψ F a) :=
  .extLamEq h.inclusion h.ctx h.family h.boundary e r

/-- β at the generic point, with both the family and the boundary weakened. -/
def openIntro (x : HasType (B.over ψ) (Γ.ps .weaken) b F)
    (r : TmEq (B.over φ) (Γ.ps .weaken) b a F) :
    TmEq (B.over ψ) (Γ.ps .weaken) (Tm.extLam ψ b).openSection b F := by
  let k := BaseMap.enter h.ctx.wf ψ (B := B)
  have c' := h.family.rebase (k.over ψ)
  have a' := h.boundary.rebase (k.over φ)
  have b' := x.rebase (k.over ψ)
  have r' := r.rebase (k.over φ)
  simp only [Ctx.weak_lift] at c' a' b' r'
  have e := Derivation.extBeta h.inclusion (h.ctx.rebase k) c' a' b' r'
    (.var 0) (genericMember h.ctx.wf ψ)
  rw [Tm.point_reopen, Ty.point_reopen] at e
  exact e

end ExtensionData

/-- A function on a shape is an extension with empty boundary. -/
def Ty.shapePi (ψ : Shape I) (F : Ty S (n+1) m) : Ty S n m :=
  .ext (.empty I) ψ F .abort

def emptyData (w : WFContext B Γ) (d : IsType (B.over ψ) (Γ.ps .weaken) F) :
    ExtensionData B Γ (.empty I) ψ F .abort :=
  let j := Shape.Inclusion.ofEmpty (T := T) ψ
  ⟨j, w, d, .abort (genericMember w.wf (.empty I) (B := B)) (d.restrict w.wf j)⟩

def Derivation.shapeLam (w : WFContext B Γ) (x : HasType (B.over ψ) (Γ.ps .weaken) b F) :
    HasType B Γ (.extLam ψ b) (.shapePi ψ F) :=
  let h := emptyData w x.regular.out
  h.intro x (.abortEq (genericMember w.wf (.empty I) (B := B)) (x.restrict w.wf h.inclusion))

end RSTT.Ordinary
