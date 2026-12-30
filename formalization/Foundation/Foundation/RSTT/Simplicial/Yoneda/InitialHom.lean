import Foundation.RSTT.Simplicial.Yoneda.InitialTotal

/-!
# Arrows between explicit elements of the total type (RS 4.3)

A glued pair and a pair of glued endpoints give judgmentally equal
boundary data. The conversion is explicit in both directions.
-/
namespace RSTT.Simplicial.Segal.InitialFiber

variable {decls : List (Arity sig)}
open Ordinary

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D : Ty sig n m} {x y z f g h k a b c d u v r : Tm sig n m} {σ : TSub sig n m l}
  {s t : Point sig n} {I : Cube sig} {K : Shape I}
  {P Q : Ty sig n (m+1)}

def fields (P : Ty sig n (m+1)) (u v : Tm sig n m) :=
  overHom (through (P.sub (TSub.lift TSub.shift)) (Tm.var 0).openSection)
    (u.sub TSub.shift) (v.sub TSub.shift)

def arrowTotal (A : Ty sig n m) (P : Ty sig n (m+1)) (x u y v : Tm sig n m) :=
  hom (.sigma A P) (.pair x u) (.pair y v)

theorem fields_eq (P : Ty sig n (m+1)) (u v : Tm sig n m) :
    Ty.sectionFiber boundary₁ line (P.ps .weaken) (ends (u.ps .weaken) (v.ps .weaken) (.var 0)) =
      fields P u v := by
  simp only [Ty.sectionFiber, fields, overHom, through, ends, Tm.sub, Ty.mixed, TSub.ps_lift, Tm.mixed]
  rfl

variable (p : IsType B (Γ.snoc A) P) (X : HasType B Γ x A) (U : HasType B Γ u (fiberAt P x))
  (Y : HasType B Γ y A) (V : HasType B Γ v (fiberAt P y))
include p X U Y V

def branches (K : Shape interval) (i : Shape.Inclusion theory K boundary₁) :
    Branches (B.over K) (Γ.ps .weaken) (lo.atPoint (.var 0)) (hi.atPoint (.var 0))
      (u.ps .weaken) (v.ps .weaken)
      (through P (ends (x.ps .weaken) (y.ps .weaken) (.var 0))) := by
  let w := X.regular.ctx.wf
  let E := endpoints X Y
  let z := E.typed.restrict w i
  let a := Derivation.conv (U.rebase (.enter w lo)) (Derivation.tySym (alongEq p E.first))
  let b := Derivation.conv (V.rebase (.enter w hi)) (Derivation.tySym (alongEq p E.second))
  let t := genericMember (B := B) w (lo.inter hi)
  let bot : Holds (B.over (lo.inter hi)) .bot :=
    ⟨t.context, distinct (.trans t.proof.left t.proof.right)⟩
  let r := (Derivation.abortEq bot (a.restrict w (.interLeft lo hi))).trans
    (Derivation.abortEq bot (b.restrict w (.interRight lo hi))).sym
  exact ⟨includeMember (B := B.over K) (ψ := boundary₁) i (.var 0) (genericMember w K),
    (p.rebase (.enter w K)).instantiate z.regular.ctx z,
    overBranch K w a, overBranch K w b, overBranch K w r⟩

def secondAtEnds :
    HasType (B.over boundary₁) (Γ.ps .weaken) (ends (u.ps .weaken) (v.ps .weaken) (.var 0))
      (through P (ends (x.ps .weaken) (y.ps .weaken) (.var 0))) :=
  (branches p X U Y V boundary₁ (.refl _)).paste

def pairData :
    PairExtension B Γ boundary₁ line (A.ps .weaken) (P.ps .weaken)
      (ends (x.ps .weaken) (y.ps .weaken) (.var 0))
      (ends (u.ps .weaken) (v.ps .weaken) (.var 0)) :=
  ⟨homData X Y, p.rebase (.enter X.regular.ctx.wf line), secondAtEnds p X U Y V⟩

def firstEnds : TmEq (B.over lo) (Γ.ps .weaken)
    (ends (u.ps .weaken) (v.ps .weaken) (.var 0)) (u.ps .weaken)
    (through P (ends (x.ps .weaken) (y.ps .weaken) (.var 0))) :=
  (branches p X U Y V lo (.unionLeft lo hi)).betaL (genericMember X.regular.ctx.wf lo)

def lastEnds : TmEq (B.over hi) (Γ.ps .weaken)
    (ends (u.ps .weaken) (v.ps .weaken) (.var 0)) (v.ps .weaken)
    (through P (ends (x.ps .weaken) (y.ps .weaken) (.var 0))) :=
  (branches p X U Y V hi (.unionRight lo hi)).betaR (genericMember X.regular.ctx.wf hi)

def splitEq :
    TyEq B Γ (Ty.extSigma boundary₁ line (A.ps .weaken) (P.ps .weaken)
      (ends (x.ps .weaken) (y.ps .weaken) (.var 0))
      (ends (u.ps .weaken) (v.ps .weaken) (.var 0))) (arrowTotal A P x u y v) := by
  let w := X.regular.ctx.wf
  let D := pairData p X U Y V
  let Z := endpoints (Derivation.pair X.regular.out p X U) (Derivation.pair Y.regular.out p Y V)
  let E := endpoints X Y
  let l := (p.rebase (.enter w lo)).pairCongr E.first (firstEnds p X U Y V)
  let h := (p.rebase (.enter w hi)).pairCongr E.second (lastEnds p X U Y V)
  exact .extEq D.inclusion D.ctx (.tyRefl D.leftData.family) (Z.unique D.leftData.boundary l h)

def split (h : Contr B Γ (arrowTotal A P x u y v)) :
    Contr B Γ (.sigma (hom A x y) (fields P u v)) := by
  rw [← fields_eq]
  exact (pairData p X U Y V).iso.contractRight (h.convertContr (.tySym (splitEq p X U Y V)))

def combine (h : Contr B Γ (.sigma (hom A x y) (fields P u v))) :
    Contr B Γ (arrowTotal A P x u y v) := by
  let e := (pairData p X U Y V).iso
  rw [← fields_eq] at h
  exact ((JudgmentalRetract.mk e.forward e.backward e.left).contract h).convertContr (splitEq p X U Y V)

end RSTT.Simplicial.Segal.InitialFiber
