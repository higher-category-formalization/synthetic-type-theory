import Foundation.RSTT.Simplicial.Segal.Fillers

/-!
# A free horn is recovered from its two edges

In particular this works for a neutral variable k. Replacing the horn
by a paste of its restrictions needs judgmental equality on both faces.
-/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D : Ty sig n m} {x y z f g h k : Tm sig n m} {σ : TSub sig n m l}
  {s t : Point sig n}

inductive Side
  | bottom
  | right

namespace Side

def point : Side → Point sig n → Point sig n
  | .bottom, t => .pair t zero
  | .right, t => .pair one t

theorem typed {Ξ : CubeCtx sig n} (i : Side) (a : Typed Ξ s interval) :
    Typed Ξ (i.point s) (power 2) := by
  cases i
  · exact .pair a typedZero
  · exact .pair typedOne a

def member (i : Side) (w : WF B.cube B.faces) (a : Typed B.cube s interval) :
    Holds B (horn₂₁.atPoint (i.point s)) := by
  cases i
  · exact ⟨w, .inr (.eq (.fst (.pair a typedZero)) typedOne) (.betaSnd a typedZero)⟩
  · exact ⟨w, .inl (.betaFst typedOne a) (.eq (.snd (.pair typedOne a)) typedZero)⟩

def congr (i : Side) (a : Typed B.cube s interval) (_b : Typed B.cube t interval)
    (e : Holds B (.eq s t)) : Holds B (.eq (i.point s) (i.point t)) := by
  cases i
  · exact ⟨e.context, .pairCongr a typedZero e.proof (.refl typedZero)⟩
  · exact ⟨e.context, .pairCongr typedOne a (.refl typedOne) e.proof⟩

def body (i : Side) (k : Tm sig n m) : Tm sig (n+1) m := atP k (i.point (.var 0))
def edge (i : Side) (k : Tm sig n m) : Tm sig n m := .extLam line (i.body k)
def source (i : Side) (k : Tm sig n m) : Tm sig n m := .eval k (i.point zero)
def target (i : Side) (k : Tm sig n m) : Tm sig n m := .eval k (i.point one)

variable (i : Side) (d : HasType B Γ k (.diagram horn₂₁ A))
include d

def src : HasType B Γ (i.source k) A :=
  Diagram.eval d (i.typed typedZero) (i.member d.regular.ctx.wf typedZero)

def tgt : HasType B Γ (i.target k) A :=
  Diagram.eval d (i.typed typedOne) (i.member d.regular.ctx.wf typedOne)

def bodyTyped (U : Shape interval) : HasType (B.over U) (Γ.ps .weaken) (i.body k) (A.ps .weaken) :=
  let t := Diagram.enter d U
  Diagram.eval t (i.typed (.var 0)) (i.member t.regular.ctx.wf (.var 0))

def endsEq : TmEq (B.over boundary₁) (Γ.ps .weaken) (i.body k)
    (ends ((i.source k).ps .weaken) ((i.target k).ps .weaken) (.var 0)) (A.ps .weaken) := by
  let w := d.regular.ctx.wf
  refine (endpoints (i.src d) (i.tgt d)).unique (i.bodyTyped d boundary₁) ?_ ?_
  · let a := genericMember (B := B) w lo
    let e := Diagram.evalEq (Diagram.enter d lo) (i.typed (.var 0)) (i.typed typedZero)
      (i.member a.context (.var 0)) (i.member a.context typedZero)
      (i.congr (.var 0) typedZero ⟨a.context, a.proof.symm⟩)
    cases i <;> exact e
  · let a := genericMember (B := B) w hi
    let e := Diagram.evalEq (Diagram.enter d hi) (i.typed (.var 0)) (i.typed typedOne)
      (i.member a.context (.var 0)) (i.member a.context typedOne)
      (i.congr (.var 0) typedOne a)
    cases i <;> exact e

def read : Edge B Γ A (i.source k) (i.target k) (i.edge k) :=
  ⟨i.src d, i.tgt d, (homData (i.src d) (i.tgt d)).intro (i.bodyTyped d line) (i.endsEq d)⟩

def beta : TmEq (B.over line) (Γ.ps .weaken) (i.edge k).openSection (i.body k) (A.ps .weaken) :=
  (homData (i.src d) (i.tgt d)).openIntro (i.bodyTyped d line) (i.endsEq d)

def eastEq : TmEq (B.over east) (Γ.ps .weaken) k.openSection (atP (right.edge k) sndP) (A.ps .weaken) := by
  let w := d.regular.ctx.wf
  let p : Typed (B.over east).cube (.var 0) (power 2) := .var 0
  let a := genericMember (B := B) w east
  have t := faceEq (K := east) w (right.beta d) p.snd ⟨a.context, .truth⟩
  rw [open_change, body, atP, Tm.ps, Tm.ps_comp, weak_change] at t
  let e := Diagram.evalEq (Diagram.enter d east) p (right.typed p.snd)
    (includeMember (.unionLeft east south) p a) (right.member a.context p.snd)
    ⟨a.context, .trans (.eta p) (.pairCongr p.fst p.snd a.proof (.refl p.snd))⟩
  exact e.trans t.sym

def southEq : TmEq (B.over south) (Γ.ps .weaken) k.openSection (atP (bottom.edge k) fstP) (A.ps .weaken) := by
  let w := d.regular.ctx.wf
  let p : Typed (B.over south).cube (.var 0) (power 2) := .var 0
  let a := genericMember (B := B) w south
  have t := faceEq (K := south) w (bottom.beta d) p.fst ⟨a.context, .truth⟩
  rw [open_change, body, atP, Tm.ps, Tm.ps_comp, weak_change] at t
  let e := Diagram.evalEq (Diagram.enter d south) p (bottom.typed p.fst)
    (includeMember (.unionRight east south) p a) (bottom.member a.context p.fst)
    ⟨a.context, .trans (.eta p) (.pairCongr p.fst p.snd (.refl p.fst) a.proof)⟩
  exact e.trans t.sym

/-- The common vertex is k(1,0) in both typings. -/
def recover : TmEq (B.over horn₂₁) (Γ.ps .weaken) k.openSection
    (elbow (bottom.edge k) (right.edge k)) (A.ps .weaken) :=
  (horn (bottom.read d) (right.read d)).unique d.openSection (eastEq d) (southEq d)

end Side

def filling (A : Ty sig n m) (k : Tm sig n m) : Ty sig n m :=
  .ext horn₂₁ triangle (A.ps .weaken) k.openSection

def canonical (u : Edge B Γ A x y f) (v : Edge B Γ A y z g) :
    HasType B Γ (.extLam horn₂₁ (elbow f g)) (.diagram horn₂₁ A) :=
  .shapeLam u.src.regular.ctx (horn u v).typed

def compareCanonical (u : Edge B Γ A x y f) (v : Edge B Γ A y z g) :
    TyEq B Γ (filling A (.extLam horn₂₁ (elbow f g))) (filler A f g) :=
  let d := fillerData u v
  .extEq d.inclusion d.ctx (.tyRefl d.family) (Diagram.openBeta d.ctx (horn u v).typed)

def compareHorn (d : HasType B Γ k (.diagram horn₂₁ A)) :
    TyEq B Γ (filling A k) (filler A (Side.bottom.edge k) (Side.right.edge k)) :=
  let u := fillerData (Side.bottom.read d) (Side.right.read d)
  .extEq u.inclusion u.ctx (.tyRefl u.family) (Side.recover d)

end RSTT.Simplicial.Segal
