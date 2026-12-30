import Foundation.RSTT.Simplicial.Segal.Characterization
import Foundation.RSTT.Ordinary.Derived.ExchangeMaps

/-!
# RS 5.6 for ordinary dependent products

Exchange the type of strict fillers with the product. Only the
particular family of fillers at the generic horn needs weak funext.
-/
namespace RSTT.Ordinary
variable {S : Signature} {T : Language S} {n m : Nat} {B : Base T n} {Γ : Ctx S n m}
  {X : Ty S n m} {P : Ty S n (m+1)}

/-- Weak function extensionality for a single ordinary family. -/
def Ty.weakFunext (X : Ty S n m) (P : Ty S n (m+1)) : Ty S n m :=
  (Ty.pi X P.isContr).arrow (Ty.pi X P).isContr

def Derivation.weakFunext (p : IsType B (Γ.snoc X) P) : IsType B Γ (X.weakFunext P) :=
  let t := p.regular.ctx.openCtx.2
  (Derivation.piF t p.isContr).arr (Derivation.piF t p).isContr

def Witness.contractPi (ax : Witness B Γ (X.weakFunext P))
    (d : Contr B (Γ.snoc X) P) : Contr B Γ (.pi X P) :=
  (ax.typed.applyArrow d.lam.typed).witness

end RSTT.Ordinary

namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D : Ty sig n m} {x y z w f g h k a b c d : Tm sig n m} {σ : TSub sig n m l}

variable {X : Ty sig n m} {Y : Ty sig n (m+1)}
  {p : Tm sig (n+1) m}

/-- From a contraction at a free horn to the Segal condition. -/
def fromGeneric (t : IsType B Γ A)
    (d : Contr B (Γ.snoc (.diagram horn₂₁ A)) (filling (A.sub TSub.shift) (.var 0))) :
    Witness B Γ (isSegal A) := by
  apply fromRestriction t
  apply (stages t).projection.equivalence
  simp only [filling, Ty.mixed] at d
  exact d

/-- Use a boundary body without first requiring it to be an openSection. -/
def openFilling (s : Witness B Γ (isSegal A))
    (b : HasType (B.over horn₂₁) (Γ.ps .weaken) p (A.ps .weaken)) :
    Contr B Γ (.ext horn₂₁ triangle (A.ps .weaken) p) :=
  let w := s.typed.regular.ctx
  let v := Derivation.shapeLam w b
  let a := s.typed.regular.out.openPi.1
  (fromSegalAt v s).convertContr (.extEq horn₂₁InSimplex w
    (.tyRefl (a.rebase (.enter w.wf triangle))) (Diagram.openBeta w b))

def piData (y : IsType B (Γ.snoc X) Y)
    (u : HasType B Γ k (.diagram horn₂₁ (.pi X Y))) :
    Exchange B Γ horn₂₁ triangle X (Y.ps .weaken) k.openSection :=
  let w := y.regular.ctx
  ⟨horn₂₁InSimplex, w.openCtx.2, y.rebase (.enter w.wf triangle), u.openSection⟩

def piAt (y : IsType B (Γ.snoc X) Y) (s : Witness B (Γ.snoc X) (isSegal Y))
    (u : HasType B Γ k (.diagram horn₂₁ (.pi X Y)))
    (ax : Witness B Γ (X.weakFunext (.ext horn₂₁ triangle (Y.ps .weaken) k.openSection.expand))) :
    Contr B Γ (filling (.pi X Y) k) :=
  let d := piData y u
  let c := ax.contractPi (openFilling s d.rightData.boundary)
  (JudgmentalRetract.mk d.iso.forward d.iso.backward d.iso.left).contract c

/-- A single object-language premise in the context extended by the horn. -/
def piPremise (X : Ty sig n m) (Y : Ty sig n (m+1)) : Ty sig n (m+1) :=
  (X.sub TSub.shift).weakFunext (.ext horn₂₁ triangle
    ((Y.sub (TSub.lift TSub.shift)).ps .weaken) (Tm.var 0).openSection.expand)

def piPremiseFamily (y : IsType B (Γ.snoc X) Y) :
    IsType B ((Γ.snoc (.diagram horn₂₁ (.pi X Y))).snoc (X.sub TSub.shift))
      (.ext horn₂₁ triangle ((Y.sub (TSub.lift TSub.shift)).ps .weaken)
        (Tm.var 0).openSection.expand) := by
  let t := y.regular.ctx.openCtx.2
  let l := Diagram.form horn₂₁ (.piF t y)
  let a := t.wk l
  let d := (TypedSubst.shift l.extend).lift a.extend (.tyRefl a)
  have h := l.newest
  rw [Ty.diagram_sub, Ty.sub] at h
  exact (piData (y.replace d) h).rightData.form

def piPremiseForm (y : IsType B (Γ.snoc X) Y) :
    IsType B (Γ.snoc (.diagram horn₂₁ (.pi X Y))) (piPremise X Y) :=
  (piPremiseFamily y).weakFunext

/-- Corollary 5.6, ordinary index. No assumption on shape products. -/
def segalPi (y : IsType B (Γ.snoc X) Y) (s : Witness B (Γ.snoc X) (isSegal Y))
    (ax : Witness B (Γ.snoc (.diagram horn₂₁ (.pi X Y))) (piPremise X Y)) :
    Witness B Γ (isSegal (.pi X Y)) := by
  let t := y.regular.ctx.openCtx.2
  let p := Derivation.piF t y
  let l := Diagram.form horn₂₁ p
  let a := t.wk l
  let d := (TypedSubst.shift l.extend).lift a.extend (.tyRefl a)
  have h := l.newest
  rw [Ty.diagram_sub, Ty.sub] at h
  have q := s.subst d
  rw [isSegal_sub] at q
  apply fromGeneric p
  rw [Ty.sub]
  exact piAt (y.replace d) q h ax

end RSTT.Simplicial.Segal
