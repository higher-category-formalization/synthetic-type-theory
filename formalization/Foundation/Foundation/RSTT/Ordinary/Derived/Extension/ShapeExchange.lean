import Foundation.RSTT.Ordinary.Derived.Identity.Criterion
import Foundation.RSTT.Ordinary.Derived.Extension.Common

/-!
# Exchange of a prescribed extension and a shape product

A direct special case of RS 4.2. Swapping the two independent points
twice suffices. This keeps the empty boundary literally abort, without
passing through a product cube or adding shape conversions.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S} {n m l : Nat} {B : Base T n} {Γ : Ctx S n m}
  {I J : Cube S} {φ ψ : Shape I} {D : Shape J}
  {X Y : Ty S (n+1) m} {a b : Tm S (n+1) m} {f g : Tm S n m}

def ExtensionData.equal (h : ExtensionData B Γ φ ψ X a)
    (u : HasType B Γ f (.ext φ ψ X a)) (v : HasType B Γ g (.ext φ ψ X a))
    (e : TmEq (B.over ψ) (Γ.ps .weaken) f.openSection g.openSection X) :
    TmEq B Γ f g (.ext φ ψ X a) :=
  .trans (.extEta u) (.trans (h.congr e (u.openBoundary h.ctx.wf)) (.sym (.extEta v)))

def Derivation.openShapeBeta (u : HasType (B.over D) (Γ.ps .weaken) b Y)
    (w : WFContext B Γ) :
    TmEq (B.over D) (Γ.ps .weaken) (Tm.extLam D b).openSection b Y :=
  let h := emptyData w u.regular.out
  h.openIntro u (.abortEq (genericMember w.wf (.empty J) (B := B)) (u.restrict w.wf h.inclusion))

structure ShapeExchange (B : Base T n) (Γ : Ctx S n m) {I J : Cube S}
    (φ ψ : Shape I) (D : Shape J) (Y : Ty S (n+1) m) (a : Tm S (n+1) m) where
  inclusion : Shape.Inclusion T φ ψ
  ctx : WFContext B Γ
  family : IsType (B.over D) (Γ.ps .weaken) Y
  boundary : HasType (B.over φ) (Γ.ps .weaken) a ((Ty.shapePi D Y).ps .weaken)

namespace ShapeExchange

abbrev swap (S : Signature) (n : Nat) : PSub S (n+2) (n+2) := .ofRen Ren.exchange

theorem involution : PSub.comp (swap S n) (swap S n) = Point.var := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => cases i using Fin.cases <;> rfl

theorem moveLeft : PSub.comp (.lift .weaken) (swap S n) = .weaken := by
  funext i
  cases i using Fin.cases <;> rfl

theorem moveRight : PSub.comp .weaken (swap S n) = .lift .weaken := by
  funext i
  cases i using Fin.cases <;> rfl

def flip (b : Tm S (n+2) m) : Tm S (n+2) m := b.ps (swap S n)

theorem flip_flip (b : Tm S (n+2) m) : flip (flip b) = b := by
  rw [flip, flip, Tm.ps_comp, involution, Tm.ps_id]

def flipEq {p q : Tm S (n+2) m} {Z : Ty S (n+2) m}
    (w : WF B.cube B.faces)
    (e : TmEq ((B.over ψ).over D) ((Γ.ps .weaken).ps .weaken) p q Z) :
    TmEq ((B.over D).over ψ) ((Γ.ps .weaken).ps .weaken) (flip p) (flip q)
      (Z.ps (swap S n)) := by
  have t := e.rebase (.swapShapes w ψ D)
  rw [Ctx.ps_comp, Ctx.ps_comp] at t
  rw [Ctx.ps_comp]
  exact t

def face (Y : Ty S (n+1) m) (φ ψ : Shape I) (a : Tm S (n+1) m) : Ty S (n+1) m :=
  .ext φ ψ (Y.ps .weaken) (flip a.openSection)

def transpose (ψ : Shape I) (D : Shape J) (f : Tm S n m) : Tm S n m :=
  .extLam D (.extLam ψ (flip f.openSection.openSection))

variable (h : ShapeExchange B Γ φ ψ D Y a)
include h

def left : ExtensionData B Γ φ ψ ((Ty.shapePi D Y).ps .weaken) a :=
  ⟨h.inclusion, h.ctx, (emptyData h.ctx h.family).form.rebase (.enter h.ctx.wf ψ), h.boundary⟩

def boundaryBody :
    HasType ((B.over D).over φ) ((Γ.ps .weaken).ps .weaken)
      (flip a.openSection) (Y.ps .weaken) := by
  have e := flipEq h.ctx.wf (.refl h.boundary.openSection)
  rw [Ty.ps_comp, moveLeft] at e
  exact e.regular.out.2.1

def inner : ExtensionData (B.over D) (Γ.ps .weaken) φ ψ (Y.ps .weaken) (flip a.openSection) :=
  ⟨h.inclusion, h.family.regular.ctx, h.family.rebase (.enter h.family.regular.ctx.wf ψ),
    h.boundaryBody⟩

def right : ExtensionData B Γ (.empty J) D (face Y φ ψ a) .abort :=
  emptyData h.ctx h.inner.form

def front (u : HasType B Γ f (.ext φ ψ ((Ty.shapePi D Y).ps .weaken) a)) :
    HasType ((B.over D).over ψ) ((Γ.ps .weaken).ps .weaken)
      (flip f.openSection.openSection) (Y.ps .weaken) := by
  have e := flipEq h.ctx.wf (.refl u.openSection.openSection)
  rw [Ty.ps_comp, moveLeft] at e
  exact e.regular.out.2.1

def frontEq (u : HasType B Γ f (.ext φ ψ ((Ty.shapePi D Y).ps .weaken) a)) :
    TmEq ((B.over D).over φ) ((Γ.ps .weaken).ps .weaken)
      (flip f.openSection.openSection) (flip a.openSection) (Y.ps .weaken) := by
  have e := flipEq h.ctx.wf (u.openBoundary h.ctx.wf).openEq
  rw [Ty.ps_comp, moveLeft] at e
  exact e

def forward (u : HasType B Γ f (.ext φ ψ ((Ty.shapePi D Y).ps .weaken) a)) :
    HasType B Γ (transpose ψ D f) (.shapePi D (face Y φ ψ a)) :=
  .shapeLam h.ctx (h.inner.intro (h.front u) (h.frontEq u))


def back (v : HasType B Γ g (.shapePi D (face Y φ ψ a))) :
    HasType ((B.over ψ).over D) ((Γ.ps .weaken).ps .weaken)
      (flip g.openSection.openSection) (Y.ps (.lift .weaken)) := by
  have e := flipEq h.ctx.wf (.refl v.openSection.openSection)
  rw [Ty.ps_comp, moveRight] at e
  exact e.regular.out.2.1

def backEq (v : HasType B Γ g (.shapePi D (face Y φ ψ a))) :
    TmEq ((B.over φ).over D) ((Γ.ps .weaken).ps .weaken)
      (flip g.openSection.openSection) a.openSection (Y.ps (.lift .weaken)) := by
  have e := flipEq h.ctx.wf (v.openSection.openBoundary h.family.regular.ctx.wf)
  rw [Ty.ps_comp, moveRight, flip_flip] at e
  exact e

def backBoundary (v : HasType B Γ g (.shapePi D (face Y φ ψ a))) :
    TmEq (B.over φ) (Γ.ps .weaken) (.extLam D (flip g.openSection.openSection)) a
      ((Ty.shapePi D Y).ps .weaken) :=
  let e := h.backEq v
  let t := e.regular.out.2.1
  h.boundary.regular.out.openExt.equal (.shapeLam h.boundary.regular.ctx t) h.boundary
    ((t.openShapeBeta h.boundary.regular.ctx).trans e)

def backward (v : HasType B Γ g (.shapePi D (face Y φ ψ a))) :
    HasType B Γ (transpose D ψ g) (.ext φ ψ ((Ty.shapePi D Y).ps .weaken) a) :=
  h.left.intro (.shapeLam h.left.family.regular.ctx (h.back v)) (h.backBoundary v)

def forwardBeta (u : HasType B Γ f (.ext φ ψ ((Ty.shapePi D Y).ps .weaken) a)) :
    TmEq ((B.over D).over ψ) ((Γ.ps .weaken).ps .weaken)
      (transpose ψ D f).openSection.openSection (flip f.openSection.openSection)
      (Y.ps .weaken) :=
  let e := (h.inner.intro (h.front u) (h.frontEq u)).openShapeBeta h.ctx
  e.openEq.trans (h.inner.openIntro (h.front u) (h.frontEq u))

def backwardBeta (v : HasType B Γ g (.shapePi D (face Y φ ψ a))) :
    TmEq ((B.over ψ).over D) ((Γ.ps .weaken).ps .weaken)
      (transpose D ψ g).openSection.openSection (flip g.openSection.openSection)
      (Y.ps (.lift .weaken)) :=
  let w := h.left.family.regular.ctx
  let e := h.left.openIntro (.shapeLam w (h.back v)) (h.backBoundary v)
  e.openEq.trans ((h.back v).openShapeBeta w)

def backwardForward (u : HasType B Γ f (.ext φ ψ ((Ty.shapePi D Y).ps .weaken) a)) :
    TmEq B Γ (transpose D ψ (transpose ψ D f)) f (.ext φ ψ ((Ty.shapePi D Y).ps .weaken) a) := by
  have e := flipEq h.ctx.wf (h.forwardBeta u)
  rw [flip_flip, Ty.ps_comp, moveRight] at e
  let v := h.forward u
  exact h.left.equal (h.backward v) u
    (h.left.family.openExt.equal (h.backward v).openSection u.openSection
      ((h.backwardBeta v).trans e))

def forwardBackward (v : HasType B Γ g (.shapePi D (face Y φ ψ a))) :
    TmEq B Γ (transpose ψ D (transpose D ψ g)) g (.shapePi D (face Y φ ψ a)) := by
  have e := flipEq h.ctx.wf (h.backwardBeta v)
  rw [flip_flip, Ty.ps_comp, moveLeft] at e
  let u := h.backward v
  exact h.right.equal (h.forward u) v
    (h.inner.equal (h.forward u).openSection v.openSection ((h.forwardBeta u).trans e))


omit h in
theorem transpose_sub (ψ : Shape I) (D : Shape J) (f : Tm S n m) (σ : TSub S n m l) :
    (transpose ψ D f).sub σ = transpose ψ D (f.sub σ) := by
  simp only [transpose, flip, Tm.sub, ← Tm.openSection_sub, Tm.mixed, TSub.ps_ps]
  rfl

def weaken {W : Ty S n m} (w : WFContext B (Γ.snoc W)) :
    ShapeExchange B (Γ.snoc W) φ ψ D (Y.sub TSub.shift) (a.sub TSub.shift) := by
  have v := (h.left.form.weaken w).openExt.boundary
  simp only [← Ty.mixed, Ty.shapePi, Ty.sub, Tm.sub] at v
  exact ⟨h.inclusion, w, h.family.weaken (w.rebase (.enter h.ctx.wf D)), v⟩

omit h in
theorem left_shift (φ ψ : Shape I) (D : Shape J) (Y : Ty S (n+1) m) (a : Tm S (n+1) m) :
    (Ty.ext φ ψ ((Ty.shapePi D Y).ps .weaken) a).sub TSub.shift =
      .ext φ ψ ((Ty.shapePi D (Y.sub TSub.shift)).ps .weaken) (a.sub TSub.shift) := by
  rw [Ty.sub, ← Ty.mixed]
  rfl

omit h in
theorem right_shift (φ ψ : Shape I) (D : Shape J) (Y : Ty S (n+1) m) (a : Tm S (n+1) m) :
    (Ty.shapePi D (face Y φ ψ a)).sub TSub.shift =
      .shapePi D (face (Y.sub TSub.shift) φ ψ (a.sub TSub.shift)) := by
  simp only [Ty.shapePi, face, flip, Ty.sub, Tm.sub, ← Tm.openSection_sub, Ty.mixed, Tm.mixed]
  rfl

def iso : JudgmentalIso B Γ (.ext φ ψ ((Ty.shapePi D Y).ps .weaken) a)
    (.shapePi D (face Y φ ψ a)) (.lam (transpose ψ D (.var 0))) (.lam (transpose D ψ (.var 0))) := by
  let l := h.left.form
  let r := h.right.form
  have u := l.newest
  have v := r.newest
  rw [left_shift] at u
  change HasType _ _ _ ((Ty.shapePi D (face Y φ ψ a)).sub TSub.shift) at v
  rw [right_shift] at v
  refine JudgmentalIso.ofBodies ?_ ?_ ?_ ?_
  · rw [right_shift]
    exact (h.weaken l.extend).forward u
  · rw [left_shift]
    exact (h.weaken r.extend).backward v
  · rw [transpose_sub, left_shift]
    exact (h.weaken l.extend).backwardForward u
  · rw [transpose_sub, right_shift]
    exact (h.weaken r.extend).forwardBackward v

end ShapeExchange
end RSTT.Ordinary
