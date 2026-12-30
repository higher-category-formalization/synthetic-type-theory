import Foundation.RSTT.Ordinary.Conversion

/-!
Invert formation, including when the function or pair reached its
current type via conversion. The typing derivation need not end in
introduction. These operations are independent of regularity.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S}

variable {n m : Nat} {B : Base T n} {Γ : Ctx S n m} {A C : Ty S n m}
  {P : Ty S n (m+1)} {a f : Tm S n m}

/-- Formation data for a fixed pair of shapes. Inclusion evidence occurs
in judgments and can be recovered without inspecting the section term. -/
structure ExtensionData (B : Base T n) (Γ : Ctx S n m) {I : Cube S} (φ ψ : Shape I)
    (C : Ty S (n+1) m) (a : Tm S (n+1) m) where
  inclusion : Shape.Inclusion T φ ψ
  ctx : WFContext B Γ
  family : IsType (B.over ψ) (Γ.ps .weaken) C
  boundary : HasType (B.over φ) (Γ.ps .weaken) a C

private def Components (B : Base T n) (Γ : Ctx S n m) : Ty S n m → Type
  | .pi A P | .sigma A P => Derivation B Γ (.ty A) × Derivation B (Γ.snoc A) (.ty P)
  | .path A a b => IsType B Γ A × HasType B Γ a A × HasType B Γ b A
  | .unit | .symbol .. => WFContext B Γ
  | .ext φ ψ F u => ExtensionData B Γ φ ψ F u

private def Derivation.components {n m : Nat} {B : Base T n} {Γ : Ctx S n m} {A : Ty S n m}
    (d : Derivation B Γ (.ty A)) : Components B Γ A :=
  match d with
  | .unitF w | .symbolF _ w _ _ => w
  | .extF j w c a => ⟨j, w, c, a⟩
  | .pathF h x y => (h, x, y)
  | .piF a p | .sigmaF a p => (a, p)

def Derivation.openPath {b : Tm S n m} (d : IsType B Γ (.path A a b)) :
    IsType B Γ A × HasType B Γ a A × HasType B Γ b A := d.components

def Derivation.openPi (d : Derivation B Γ (.ty (.pi A P))) :
    Derivation B Γ (.ty A) × Derivation B (Γ.snoc A) (.ty P) := d.components

def Derivation.openSigma (d : Derivation B Γ (.ty (.sigma A P))) :
    Derivation B Γ (.ty A) × Derivation B (Γ.snoc A) (.ty P) := d.components

def Derivation.instantiate (p : Derivation B (Γ.snoc A) (.ty P))
    (w : Derivation B Γ .ctx) (x : Derivation B Γ (.tm a A)) : Derivation B Γ (.ty (P.sub (TSub.one a))) :=
  p.replace (.one w x)

/-- The right codomain initially lives under the left declaration. -/
def Derivation.changeDomain (p : Derivation B (Γ.snoc A) (.ty P)) (w : Derivation B Γ .ctx)
    (a : Derivation B Γ (.ty A)) (c : Derivation B Γ (.ty C)) (e : Derivation B Γ (.te A C)) :
    Derivation B (Γ.snoc C) (.ty P) :=
  p.changeCtx (CtxEq.snoc (.refl w) c a (.tySym e)).fit

/-- Apply a curried eliminator. The second domain specializes to Id a b. -/
def Derivation.applyJ {C : Ty S n (m+2)} {b p : Tm S n m}
    (j : HasType B Γ f (Ty.jType A a C)) (x : HasType B Γ b A)
    (q : HasType B Γ p (.path A a b)) :
    HasType B Γ (.app (.app f b) p) (C.atPath b p) := by
  have u := Derivation.app j x
  simp only [Ty.sub, Tm.sub, Tm.sub_comp, Ty.sub_comp] at u
  have h : TSub.comp TSub.shift (TSub.one b) = Tm.var := rfl
  rw [h, Ty.sub_id, Tm.sub_id] at u
  exact .app u q

/-- Weaken f, apply it to the new variable, and reopen the fiber. -/
def Derivation.etaBody (d : Derivation B Γ (.tm f (.pi A P))) (w : Derivation B (Γ.snoc A) .ctx) :
    Derivation B (Γ.snoc A) (.tm (.app (f.sub TSub.shift) (.var 0)) P) := by
  have t : Derivation B (Γ.snoc A) (.tm (f.sub TSub.shift)
      (.pi (A.sub TSub.shift) (P.sub (TSub.lift TSub.shift)))) := d.weaken w
  have b := Derivation.app t (.var w 0)
  rw [Ty.reopen] at b
  exact b

variable {I : Cube S} {φ ψ : Shape I} {s : Point S n}
  {F : Ty S (n+1) m} {u v : Tm S (n+1) m}

def Derivation.openExt (d : IsType B Γ (.ext φ ψ F u)) : ExtensionData B Γ φ ψ F u :=
  d.components

def Derivation.restrict {z : Judgment S (n+1) m} {Δ : Ctx S (n+1) m}
    (d : Derivation (B.over ψ) Δ z) (w : WF B.cube B.faces) (j : Shape.Inclusion T φ ψ) :
    Derivation (B.over φ) Δ z := by
  have h := d.rebase (.restrict w j)
  rw [Ctx.ps_id, Judgment.ps_id] at h
  exact h

def Derivation.atMember {z : Judgment S (n+1) m}
    (d : Derivation (B.over ψ) (Γ.ps .weaken) z) (t : Typed B.cube s I)
    (h : Holds B (ψ.atPoint s)) : Derivation B Γ (z.ps (.single s)) := by
  have r := d.rebase (.member t h)
  rw [Ctx.ps_comp, PSub.weaken_single, Ctx.ps_id] at r
  exact r

def includeMember (j : Shape.Inclusion T φ ψ) (t : Typed B.cube s I)
    (h : Holds B (φ.atPoint s)) : Holds B (ψ.atPoint s) :=
  ⟨h.context, j.apply t h.proof⟩

def genericMember (w : WF B.cube B.faces) (ψ : Shape I) :
    Holds (B.over ψ) (ψ.atPoint (.var 0)) :=
  bySlot (BaseMap.enter w ψ (B := B)).wf .here

theorem point_reopen : PSub.comp (PSub.lift (PSub.weaken : PSub S n (n+1)))
    (.single (.var 0)) = Point.var := by
  funext i
  cases i using Fin.cases <;> rfl

theorem Ty.point_reopen (F : Ty S (n+1) m) :
    (F.ps (.lift .weaken)).ps (.single (.var 0)) = F := by
  rw [ps_comp, Ordinary.point_reopen, ps_id]

theorem Tm.point_reopen (u : Tm S (n+1) m) :
    (u.ps (.lift .weaken)).ps (.single (.var 0)) = u := by
  rw [ps_comp, Ordinary.point_reopen, ps_id]

def Tm.openSection (f : Tm S n m) : Tm S (n+1) m := .eval (f.ps .weaken) (.var 0)

/-- Generic evaluation for any section, including a variable. -/
def Derivation.openAt (d : HasType B Γ f (.ext φ ψ F u)) (w : WF B.cube B.faces)
    (c : IsType (B.over ψ) (Γ.ps .weaken) F) :
    HasType (B.over ψ) (Γ.ps .weaken) f.openSection F := by
  have a := d.rebase (.enter w ψ)
  simp only [Judgment.ps, Ty.ps] at a
  have h := Derivation.evalAt a (.var 0) (genericMember w ψ) (by rw [Ty.point_reopen]; exact c)
  rw [Ty.point_reopen] at h
  exact h

def Derivation.openBoundary (d : HasType B Γ f (.ext φ ψ F u)) (w : WF B.cube B.faces) :
    TmEq (B.over φ) (Γ.ps .weaken) f.openSection u F := by
  have a := d.rebase (.enter w φ)
  simp only [Judgment.ps, Ty.ps] at a
  have h := Derivation.boundary a (.var 0) (genericMember w φ)
  rw [Ty.point_reopen, Tm.point_reopen] at h
  exact h

def ExtensionData.expand (h : ExtensionData B Γ φ ψ F u) (d : HasType B Γ f (.ext φ ψ F u)) :
    HasType B Γ (.extLam ψ f.openSection) (.ext φ ψ F u) :=
  .extIntro h.inclusion h.ctx h.family h.boundary (d.openAt h.ctx.wf h.family) (d.openBoundary h.ctx.wf)

end RSTT.Ordinary
