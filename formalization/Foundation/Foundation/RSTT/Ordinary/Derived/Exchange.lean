import Foundation.RSTT.Ordinary.Derived.Extension
import Foundation.RSTT.Ordinary.Derived.Pi

/-!
# RS v5, Theorem 4.1. Commutation of extension and ordinary product

X lives in the ambient context. Y may depend on the point and on x : X.
The prescribed section a(t) is a dependent function. On exchanging
arguments the prescribed section becomes a(t)(x).
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S} {n m l : Nat} {B : Base T n} {Γ : Ctx S n m}
  {I : Cube S} {φ ψ : Shape I} {X : Ty S n m} {Y : Ty S (n+1) (m+1)}
  {a : Tm S (n+1) m} {f g : Tm S n m}

def Ty.extPi (φ ψ : Shape I) (X : Ty S n m) (Y : Ty S (n+1) (m+1))
    (a : Tm S (n+1) m) : Ty S n m :=
  .ext φ ψ (.pi (X.ps .weaken) Y) a

def Ty.piExt (φ ψ : Shape I) (X : Ty S n m) (Y : Ty S (n+1) (m+1))
    (a : Tm S (n+1) m) : Ty S n m :=
  .pi X (.ext φ ψ Y a.expand)

def Tm.toPi (ψ : Shape I) (f : Tm S n m) : Tm S n m :=
  .lam (.extLam ψ f.openSection.expand)

def Tm.toExt (ψ : Shape I) (g : Tm S n m) : Tm S n m :=
  .extLam ψ (.lam g.expand.openSection)

/-- Parameters of the theorem as formation and typing judgments. -/
structure Exchange (B : Base T n) (Γ : Ctx S n m) {I : Cube S} (φ ψ : Shape I)
    (X : Ty S n m) (Y : Ty S (n+1) (m+1)) (a : Tm S (n+1) m) where
  inclusion : Shape.Inclusion T φ ψ
  domain : IsType B Γ X
  family : IsType (B.over ψ) ((Γ.snoc X).ps .weaken) Y
  boundary : HasType (B.over φ) (Γ.ps .weaken) a (.pi (X.ps .weaken) Y)

namespace Exchange

variable (h : Exchange B Γ φ ψ X Y a)

def leftData (h : Exchange B Γ φ ψ X Y a) :
    ExtensionData B Γ φ ψ (.pi (X.ps .weaken) Y) a :=
  let w := h.domain.regular.ctx
  ⟨h.inclusion, w, .piF (h.domain.rebase (.enter w.wf ψ)) h.family, h.boundary⟩

def rightData (h : Exchange B Γ φ ψ X Y a) :
    ExtensionData B (Γ.snoc X) φ ψ Y a.expand :=
  ⟨h.inclusion, .snoc h.domain.regular.ctx h.domain, h.family, h.boundary.expand⟩

include h

def left : IsType B Γ (.extPi φ ψ X Y a) := h.leftData.form

def right : IsType B Γ (.piExt φ ψ X Y a) := .piF h.domain h.rightData.form

def forwardBody (u : HasType B Γ f (.extPi φ ψ X Y a)) :
    HasType B (Γ.snoc X) (.extLam ψ f.openSection.expand) (.ext φ ψ Y a.expand) :=
  h.rightData.intro u.openSection.expand (u.openBoundary h.leftData.ctx.wf).expandEq

def forward (u : HasType B Γ f (.extPi φ ψ X Y a)) :
    HasType B Γ (f.toPi ψ) (.piExt φ ψ X Y a) :=
  .lam h.domain (h.forwardBody u)

def backwardBody (v : HasType B Γ g (.piExt φ ψ X Y a)) :
    HasType (B.over ψ) (Γ.ps .weaken) (.lam g.expand.openSection) (.pi (X.ps .weaken) Y) :=
  .lam h.leftData.family.openPi.1 v.expand.openSection

/-- The last step on the boundary uses ordinary Π-η for a(t). -/
def backwardBoundary (v : HasType B Γ g (.piExt φ ψ X Y a)) :
    TmEq (B.over φ) (Γ.ps .weaken) (.lam g.expand.openSection) a (.pi (X.ps .weaken) Y) :=
  let e := v.expand.openBoundary h.leftData.ctx.wf
  .trans (.lamEq h.boundary.regular.out.openPi.1 e) (.sym (.piEta h.boundary))

def backward (v : HasType B Γ g (.piExt φ ψ X Y a)) :
    HasType B Γ (g.toExt ψ) (.extPi φ ψ X Y a) :=
  h.leftData.intro (h.backwardBody v) (h.backwardBoundary v)

def backwardForward (u : HasType B Γ f (.extPi φ ψ X Y a)) :
    TmEq B Γ ((f.toPi ψ).toExt ψ) f (.extPi φ ψ X Y a) :=
  let e := (h.forwardBody u).expandLam.openEq
  let p := h.rightData.openIntro u.openSection.expand (u.openBoundary h.leftData.ctx.wf).expandEq
  let q := (Derivation.lamEq h.leftData.family.openPi.1 (e.trans p)).trans (.sym (.piEta u.openSection))
  .trans (h.leftData.congr q (h.backwardBoundary (h.forward u))) (.sym (.extEta u))

def forwardBackward (v : HasType B Γ g (.piExt φ ψ X Y a)) :
    TmEq B Γ ((g.toExt ψ).toPi ψ) g (.piExt φ ψ X Y a) :=
  let e := (h.leftData.openIntro (h.backwardBody v) (h.backwardBoundary v)).expandEq
  let p := e.trans v.expand.openSection.expandLam
  let r := ((h.backward v).openBoundary h.leftData.ctx.wf).expandEq
  let q := (h.rightData.congr p r).trans (.sym (.extEta v.expand))
  .trans (.lamEq h.domain q) (.sym (.piEta v))

end Exchange

end RSTT.Ordinary
