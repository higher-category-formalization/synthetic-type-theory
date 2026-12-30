import Foundation.RSTT.Simplicial.Covariant.DependentHorn

/-!
# Dependent composition (RS 8.11), diagonal and transport

An arbitrary filler over a given 2-cell has a dependent arrow as its
diagonal. The center of the contraction gives the chosen composite.
Applying this construction to the two canonical lifts proves the
composition law for transport (RS 8.16).
-/
namespace RSTT.Simplicial.Segal.DependentTriangle

variable {decls : List (Arity sig)}
open Ordinary

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D : Ty sig n m} {P : Ty sig n (m+1)} {x y u v f g : Tm sig n m}
  {a b q : Tm sig (n+1) m} {σ : TSub sig n m l}
  {s t : Point sig n}

variable {w z h k i j d : Tm sig n m} {I J : Cube sig} {U : Shape I} {V : Shape J}
  {p : Point sig (n+1)}

namespace Span

variable (S : Span B Γ A P x y z f g h k u v w i j)
include S

def diagFiber : TyEq (B.over line) (Γ.ps .weaken)
    (through P (atP k diagP)) (through P h.openSection) :=
  let r := S.src.regular.ctx.wf
  (S.family.rebase (.enter r line)).fiberEq ((S.cell.enter line).diagonalEq (.var 0))

variable (L : HasType B Γ d (.ext horn₂₁ triangle (through P k.openSection) (elbow i j)))
include L

def diagonalBody : HasType (B.over line) (Γ.ps .weaken) (atP d diagP)
    (through P h.openSection) :=
  let r := S.src.regular.ctx.wf
  let t : Typed (B.over line).cube diagP (power 2) := .pair (.var 0) (.var 0)
  let e := includeMember diagInTriangle t (Segal.diagMember (B := B) r line)
  .conv (side r L.openSection t e) S.diagFiber

def low : TmEq (B.over lo) (Γ.ps .weaken) (atP d diagP) (u.ps .weaken)
    (through P h.openSection) := by
  let r := S.src.regular.ctx.wf
  let t : Typed (B.over lo).cube (.var 0) interval := .var 0
  let a := genericMember (B := B) r lo
  let s : Holds (B.over lo) (south.atPoint diagP) :=
    ⟨a.context, .trans (.betaSnd t t) a.proof.symm⟩
  let y := ((L.openBoundary r).restrict r (.unionRight east south)).trans S.southEq
  have e := face r y (.pair t t) s
  rw [open_change, atP, Tm.ps, Tm.ps_comp, weak_change] at e
  let p := overLow (edgeAlong S.family S.cell.base S.src) S.mid S.first
  let z := endFace (U := lo) r p (.fst (.pair t t)) ⟨a.context,
    .trans a.proof (.symm (.betaFst t t))⟩
  have c := S.onSouth.rebase (show BaseMap (B.over south) (B.over lo) (changePoint diagP) from
    (BaseMap.enter r lo).assign (.pair t t) s)
  simp only [Judgment.ps, Ctx.ps_comp, through, Ty.mixed, TSub.ps_one, Ty.ps_comp,
    weak_change, open_change, atP, Tm.ps, Tm.ps_comp] at c
  exact .eqConv (e.trans (.eqConv z (.tySym c))) (S.diagFiber.restrict r ⟨.truth⟩)

def high : TmEq (B.over hi) (Γ.ps .weaken) (atP d diagP) (w.ps .weaken)
    (through P h.openSection) := by
  let r := S.src.regular.ctx.wf
  let t : Typed (B.over hi).cube (.var 0) interval := .var 0
  let a := genericMember (B := B) r hi
  let s : Holds (B.over hi) (east.atPoint diagP) :=
    ⟨a.context, .trans (.betaFst t t) a.proof⟩
  let y := ((L.openBoundary r).restrict r (.unionLeft east south)).trans S.eastEq
  have e := face r y (.pair t t) s
  rw [open_change, atP, Tm.ps, Tm.ps_comp, weak_change] at e
  let p := overHigh (edgeAlong S.family S.cell.side S.mid) S.tgt S.second
  let z := endFace (U := hi) r p (.snd (.pair t t)) ⟨a.context,
    .trans (.betaSnd t t) a.proof⟩
  have c := S.onEast.rebase (show BaseMap (B.over east) (B.over hi) (changePoint diagP) from
    (BaseMap.enter r hi).assign (.pair t t) s)
  simp only [Judgment.ps, Ctx.ps_comp, through, Ty.mixed, TSub.ps_one, Ty.ps_comp,
    weak_change, open_change, atP, Tm.ps, Tm.ps_comp] at c
  exact .eqConv (e.trans (.eqConv z (.tySym c))) (S.diagFiber.restrict r ⟨.truth⟩)

def diagonal : HasType B Γ (diagonalEdge d) (overHom (through P h.openSection) u w) :=
  (edgeAlong S.family S.cell.diag S.src).arrow S.tgt (S.diagonalBody L) (S.low L) (S.high L)

omit L in
def compose (c : Covariant B Γ A P) (ax : Relative.Funext B Γ hi line) :
    Witness B Γ (overHom (through P h.openSection) u w) :=
  (S.diagonal (S.contract c ax).center).witness

end Span

/-- RS 8.16 for arbitrary base 2-cell data, independently of Segalness. -/
def transportTriangle (c : Covariant B Γ A P) (r : TwoCell B Γ A x y z f g h k)
    (a : HasType B Γ u (fiberAt P x)) (ax : Relative.Funext B Γ hi line) :
    Path B Γ (fiberAt P z) (action c.proof.term h u)
      (action c.proof.term g (action c.proof.term f u)) :=
  let b := c.act r.base a
  let d := c.act r.side b
  let S := Span.mk c.family r a b d (c.trans r.base a) (c.trans r.side b)
  c.classify r.diag a d (S.compose c ax).typed

def transportComposition (c : Covariant B Γ A P) (s : Witness B Γ (isSegal A))
    (r : Edge B Γ A x y f) (t : Edge B Γ A y z g)
    (a : HasType B Γ u (fiberAt P x)) (ax : Relative.Funext B Γ hi line) :
    Path B Γ (fiberAt P z) (action c.proof.term (comp s.term x y z f g) u)
      (action c.proof.term g (action c.proof.term f u)) :=
  transportTriangle c (chosenCell s.typed r t) a ax

end RSTT.Simplicial.Segal.DependentTriangle
