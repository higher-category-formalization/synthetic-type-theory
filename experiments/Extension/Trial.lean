import Foundation.RSTT.Extension

/-! Downstream check of the public rules after promotion to Foundation. -/
open RSTT RSTT.Ordinary
namespace ExtensionPilot

variable {S : Signature} {T : Theory S} {n m : Nat} {B : Base T n} {Γ : Ctx S n m}
  {I : Cube S} {φ ψ : Shape I} {A : Ty S (n+1) m} {a : Tm S (n+1) m}
  {f : Tm S n m} {s : Point S n}

example (d : HasType B Γ f (.ext φ ψ A a)) (hs : Typed B.cube s I)
    (h : Holds B (ψ.atPoint s)) : HasType B Γ (.eval f s) (A.ps (.single s)) :=
  d.extApp hs h

example (d : HasType B Γ f (.ext φ ψ A a)) (hs : Typed B.cube s I)
    (h : Holds B (φ.atPoint s)) :
    TmEq B Γ (.eval f s) (a.ps (.single s)) (A.ps (.single s)) :=
  d.boundary hs h

example {X : Ty S n m} {Y : Ty S (n+1) (m+1)}
    (h : Exchange B Γ φ ψ X Y a) :
    JudgmentalIso B Γ (.ext φ ψ (.pi (X.ps .weaken) Y) a)
      (.pi X (.ext φ ψ Y (.app (a.sub TSub.shift) (.var 0))))
      (.toPiMap ψ) (.toExtMap ψ) :=
  h.iso

/-!
A downstream pointwise check. In an arbitrary ambient context evaluate
the image of an arbitrary section at x and s. The right side must
evaluate the original section at s before applying it to x.
-/

private theorem atPoint (f : Tm S n m) (s : Point S n) :
    f.openSection.ps (.single s) = .eval f s := by
  simp only [Tm.openSection, Tm.ps, Tm.ps_comp, PSub.weaken_single, Tm.ps_id]
  rfl

private theorem atArg (f x : Tm S n m) : f.expand.sub (.one x) = .app f x := by
  simp only [Tm.expand, Tm.sub, Tm.sub_comp]
  change Tm.app (f.sub Tm.var) x = _
  rw [Tm.sub_id]

private theorem underPoint (f : Tm S (n+1) m) (s : Point S n) :
    f.expand.ps (.single s) = (f.ps (.single s)).expand := by
  simp only [Tm.expand, Tm.ps, Tm.mixed]
  rfl

def evaluateForward {X : Ty S n m} {Y : Ty S (n+1) (m+1)} {x : Tm S n m}
    (h : Exchange B Γ φ ψ X Y a) (u : HasType B Γ f (.extPi φ ψ X Y a))
    (v : HasType B Γ x X) (hs : Typed B.cube s I) (mem : Holds B (ψ.atPoint s)) :
    TmEq B Γ (.eval (.app (f.toPi ψ) x) s) (.app (.eval f s) x)
      ((Y.ps (.single s)).sub (TSub.one x)) := by
  have e : TmEq (B.over ψ) ((Γ.snoc X).ps .weaken)
      (f.toPi ψ).expand.openSection f.openSection.expand Y :=
    (h.forwardBody u).expandLam.openEq.trans
      (h.rightData.openIntro u.openSection.expand (u.openBoundary h.leftData.ctx.wf).expandEq)
  have p := e.atMember hs mem
  simp only [Judgment.ps, atPoint, underPoint] at p
  have q := p.replaceEq (.one h.leftData.ctx v)
  rw [Tm.sub, atArg, atArg] at q
  exact q

def evaluateBackward {X : Ty S n m} {Y : Ty S (n+1) (m+1)} {x : Tm S n m}
    (h : Exchange B Γ φ ψ X Y a) (u : HasType B Γ f (.piExt φ ψ X Y a))
    (v : HasType B Γ x X) (hs : Typed B.cube s I) (mem : Holds B (ψ.atPoint s)) :
    TmEq B Γ (.app (.eval (f.toExt ψ) s) x) (.eval (.app f x) s)
      ((Y.ps (.single s)).sub (TSub.one x)) := by
  have e : TmEq (B.over ψ) ((Γ.snoc X).ps .weaken)
      (f.toExt ψ).openSection.expand f.expand.openSection Y :=
    (h.leftData.openIntro (h.backwardBody u) (h.backwardBoundary u)).expandEq.trans
      u.expand.openSection.expandLam
  have p := e.atMember hs mem
  simp only [Judgment.ps, atPoint, underPoint] at p
  have q := p.replaceEq (.one h.leftData.ctx v)
  rw [atArg, Tm.sub, atArg] at q
  exact q

end ExtensionPilot
