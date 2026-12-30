import Foundation.RSTT.Simplicial.Covariant.DependentFilling
import Foundation.RSTT.Simplicial.Covariant.Naturality
import Foundation.RSTT.Simplicial.Segal.Triangles

/-!
# Dependent composition (RS 8.11), the given two sides

The two dependent arrows are compared over the restriction of the
specified base triangle. Both conversions use judgmental face equations.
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

/-- Pull back both the term comparison and its varying fiber. -/
def face (r : WF B.cube B.faces)
    (e : TmEq (B.over V) (Γ.ps .weaken) a b (through P f.openSection))
    (t : Typed (B.over U).cube p J) (v : Holds (B.over U) (V.atPoint p)) :
    TmEq (B.over U) (Γ.ps .weaken) (a.ps (changePoint p)) (b.ps (changePoint p))
      (through P (atP f p)) := by
  have s : BaseMap (B.over V) (B.over U) (changePoint p) := (BaseMap.enter r U).assign t v
  have h := e.rebase s
  simp only [Judgment.ps, Ctx.ps_comp, through, Ty.mixed, TSub.ps_one, Ty.ps_comp,
    weak_change, open_change] at h
  exact h

def side (r : WF B.cube B.faces)
    (e : HasType (B.over V) (Γ.ps .weaken) i.openSection (through P f.openSection))
    (t : Typed (B.over U).cube p J) (v : Holds (B.over U) (V.atPoint p)) :
    HasType (B.over U) (Γ.ps .weaken) (atP i p) (through P (atP f p)) := by
  have h := (face r (.refl e) t v).regular.out.2.1
  rw [open_change] at h
  exact h

def endFace (r : WF B.cube B.faces)
    (e : TmEq (B.over V) (Γ.ps .weaken) i.openSection (u.ps .weaken) (through P f.openSection))
    (t : Typed (B.over U).cube p J) (v : Holds (B.over U) (V.atPoint p)) :
    TmEq (B.over U) (Γ.ps .weaken) (atP i p) (u.ps .weaken) (through P (atP f p)) := by
  have h := face r e t v
  rw [open_change, Tm.ps_comp, weak_change] at h
  exact h

/-- All the data of two dependent arrows over consecutive sides of one cell. -/
structure Span (B : Base (Language.mk theory decls) n) (Γ : Ctx sig n m) (A : Ty sig n m) (P : Ty sig n (m+1))
    (x y z f g h k u v w i j : Tm sig n m) where
  family : IsType B (Γ.snoc A) P
  cell : TwoCell B Γ A x y z f g h k
  src : HasType B Γ u (fiberAt P x)
  mid : HasType B Γ v (fiberAt P y)
  tgt : HasType B Γ w (fiberAt P z)
  first : HasType B Γ i (overHom (through P f.openSection) u v)
  second : HasType B Γ j (overHom (through P g.openSection) v w)

namespace Span
variable (S : Span B Γ A P x y z f g h k u v w i j)
include S

def onHorn : TmEq (B.over horn₂₁) (Γ.ps .weaken) k.openSection (elbow f g) (A.ps .weaken) :=
  let t := S.cell
  ((t.triangle.openBoundary S.src.regular.ctx.wf).restrict S.src.regular.ctx.wf
    (.unionRight diagonal horn₂₁)).trans (Segal.boundary t.base t.side t.diag).second

def onEast : TyEq (B.over east) (Γ.ps .weaken) (through P k.openSection)
    (through P (atP g sndP)) :=
  let r := S.src.regular.ctx.wf
  (S.family.rebase (.enter r east)).fiberEq (((S.onHorn).restrict r
    (.unionLeft east south)).trans (Segal.horn S.cell.base S.cell.side).first)

def onSouth : TyEq (B.over south) (Γ.ps .weaken) (through P k.openSection)
    (through P (atP f fstP)) :=
  let r := S.src.regular.ctx.wf
  (S.family.rebase (.enter r south)).fiberEq (((S.onHorn).restrict r
    (.unionRight east south)).trans (Segal.horn S.cell.base S.cell.side).second)

def right : HasType (B.over east) (Γ.ps .weaken) (atP j sndP) (through P k.openSection) :=
  let r := S.src.regular.ctx.wf
  .conv (side r S.second.openSection (.snd (.var 0)) ⟨(BaseMap.enter r east).wf,.truth⟩)
    (.tySym S.onEast)

def bottom : HasType (B.over south) (Γ.ps .weaken) (atP i fstP) (through P k.openSection) :=
  let r := S.src.regular.ctx.wf
  .conv (side r S.first.openSection (.fst (.var 0)) ⟨(BaseMap.enter r south).wf,.truth⟩)
    (.tySym S.onSouth)

def overlap : TmEq (B.over (east.inter south)) (Γ.ps .weaken)
    (atP j sndP) (atP i fstP) (through P k.openSection) :=
  let r := S.src.regular.ctx.wf
  let a := genericMember (B := B) r (east.inter south)
  let l := overLow (edgeAlong S.family S.cell.side S.mid) S.tgt S.second
  let h := overHigh (edgeAlong S.family S.cell.base S.src) S.mid S.first
  let d := endFace (U := east.inter south) r l (.snd (.var 0))
    ⟨a.context,a.proof.right.symm⟩
  let e := endFace (U := east.inter south) r h (.fst (.var 0)) ⟨a.context,a.proof.left⟩
  .trans (.eqConv d (.tySym (S.onEast.restrict r (.interLeft east south))))
    (.sym (.eqConv e (.tySym (S.onSouth.restrict r (.interRight east south)))))

def hornBody : HasType (B.over horn₂₁) (Γ.ps .weaken) (elbow i j) (through P k.openSection) :=
  let r := S.src.regular.ctx.wf
  .glue (genericMember r horn₂₁)
    ((S.family.rebase (.enter r horn₂₁)).instantiate S.onHorn.regular.ctx S.onHorn.regular.out.2.1)
    (overBranch horn₂₁ r S.right) (overBranch horn₂₁ r S.bottom)
    (overBranch horn₂₁ r S.overlap)

def eastEq : TmEq (B.over east) (Γ.ps .weaken) (elbow i j) (atP j sndP)
    (through P k.openSection) :=
  let r := S.src.regular.ctx.wf
  let e := genericMember (B := B) r east
  .betaL e (includeMember (.unionLeft east south) (.var 0) e) S.right.regular.out
    (overBranch east r S.right) (overBranch east r S.bottom) (overBranch east r S.overlap)

def southEq : TmEq (B.over south) (Γ.ps .weaken) (elbow i j) (atP i fstP)
    (through P k.openSection) :=
  let r := S.src.regular.ctx.wf
  let e := genericMember (B := B) r south
  .betaR e (includeMember (.unionRight east south) (.var 0) e) S.bottom.regular.out
    (overBranch south r S.right) (overBranch south r S.bottom) (overBranch south r S.overlap)

def contract (c : Covariant B Γ A P) (ax : Relative.Funext B Γ hi line) :
    Contr B Γ (.ext horn₂₁ triangle (through P k.openSection) (elbow i j)) :=
  overTriangle c S.cell.triangle.openSection S.hornBody ax

end Span
end RSTT.Simplicial.Segal.DependentTriangle
