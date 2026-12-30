import Foundation.RSTT.Simplicial.Covariant.DependentDiagonal

/-!
# Dependent boundary of a 2-cell

The diagonal meets the two sides at the endpoints. Compare the
dependent arrow on the diagonal with the horn separately on these
two intersections before gluing the complete boundary.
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

def onBranch {U V : Shape I} {r : Judgment sig (n+1) m}
    (e : WF B.cube B.faces)
    (d : Derivation (B.over (U.inter V)) (Γ.ps .weaken) r) :
    Derivation ((B.over U).add (V.atPoint (.var 0))) (Γ.ps .weaken) r := by
  have q := (BaseMap.enter (B := B) e U).wf.cons (V.atPoint_form (.var 0))
  refine d.changeFaces q ?_
  intro p i
  cases i with
  | here => exact ⟨q,.conj (.hyp (.there .here) (U.atPoint_form (.var 0)))
      (.hyp .here (V.atPoint_form (.var 0)))⟩
  | there j => exact bySlot q (.there (.there j))

abbrev joint := Simplicial.diagonal.inter horn₂₁

namespace Span
variable (S : Span B Γ A P x y z f g h k u v w i j)
include S

def onDiag : TyEq (B.over Simplicial.diagonal) (Γ.ps .weaken)
    (through P k.openSection) (through P (atP h fstP)) :=
  let r := S.src.regular.ctx.wf
  let p := ((S.cell.triangle.openBoundary r).restrict r (.unionLeft Simplicial.diagonal horn₂₁)).trans
    (Segal.boundary S.cell.base S.cell.side S.cell.diag).first
  (S.family.rebase (.enter r Simplicial.diagonal)).fiberEq p

variable (l : HasType B Γ d (overHom (through P h.openSection) u w))
include l

def long : HasType (B.over Simplicial.diagonal) (Γ.ps .weaken) (atP d fstP) (through P k.openSection) :=
  let r := S.src.regular.ctx.wf
  .conv (side r l.openSection (.fst (.var 0)) ⟨(BaseMap.enter r Simplicial.diagonal).wf,.truth⟩)
    (.tySym S.onDiag)

def atEast : TmEq (B.over (joint.inter east)) (Γ.ps .weaken)
    (atP d fstP) (elbow i j) (through P k.openSection) := by
  let K := joint.inter east
  let r := S.src.regular.ctx.wf
  let h := genericMember (B := B) r K
  let R := (Shape.Inclusion.interLeft joint east (T := theory)).trans (.interLeft Simplicial.diagonal horn₂₁)
  let E := Shape.Inclusion.interRight joint east (T := theory)
  let a := overHigh (edgeAlong S.family S.cell.diag S.src) S.tgt l
  let b := overHigh (edgeAlong S.family S.cell.side S.mid) S.tgt S.second
  let t := endFace (U := K) r a (.fst (.var 0)) ⟨h.context,h.proof.right⟩
  let p := endFace (U := K) r b (.snd (.var 0)) ⟨h.context,.trans h.proof.left.left h.proof.right⟩
  exact .trans (.eqConv t (.tySym (S.onDiag.restrict r R)))
    (.sym (.trans (S.eastEq.restrict r E) (.eqConv p (.tySym (S.onEast.restrict r E)))))

def atSouth : TmEq (B.over (joint.inter south)) (Γ.ps .weaken)
    (atP d fstP) (elbow i j) (through P k.openSection) := by
  let K := joint.inter south
  let r := S.src.regular.ctx.wf
  let h := genericMember (B := B) r K
  let R := (Shape.Inclusion.interLeft joint south (T := theory)).trans (.interLeft Simplicial.diagonal horn₂₁)
  let E := Shape.Inclusion.interRight joint south (T := theory)
  let a := overLow (edgeAlong S.family S.cell.diag S.src) S.tgt l
  let b := overLow (edgeAlong S.family S.cell.base S.src) S.mid S.first
  let m : Holds (B.over K) (lo.atPoint fstP) :=
    ⟨h.context,.trans h.proof.right.symm h.proof.left.left⟩
  let t := endFace r a (.fst (.var 0)) m
  let p := endFace r b (.fst (.var 0)) m
  exact .trans (.eqConv t (.tySym (S.onDiag.restrict r R)))
    (.sym (.trans (S.southEq.restrict r E) (.eqConv p (.tySym (S.onSouth.restrict r E)))))

def meet : TmEq (B.over joint) (Γ.ps .weaken) (atP d fstP) (elbow i j)
    (through P k.openSection) :=
  let r := S.src.regular.ctx.wf
  let t := genericMember (B := B) r joint
  .localEq (p := east.atPoint (.var 0)) (q := south.atPoint (.var 0))
    ⟨t.context,t.proof.right⟩ ((S.long l).restrict r (.interLeft Simplicial.diagonal horn₂₁))
    (S.hornBody.restrict r (.interRight Simplicial.diagonal horn₂₁))
    (onBranch r (S.atEast l))
    (onBranch r (S.atSouth l))

def rimData : ExtensionData B Γ rim triangle (through P k.openSection) (frame i j d) :=
  let r := S.src.regular.ctx
  let t := (S.family.rebase (.enter r.wf triangle)).instantiate
    S.cell.triangle.openSection.regular.ctx S.cell.triangle.openSection
  ⟨rimIn,r,t,.glue (genericMember r.wf rim) (t.restrict r.wf rimIn)
    (overBranch rim r.wf (S.long l)) (overBranch rim r.wf S.hornBody)
    (overBranch rim r.wf (S.meet l))⟩

def rimDiag : TmEq (B.over Simplicial.diagonal) (Γ.ps .weaken)
    (frame i j d) (atP d fstP) (through P k.openSection) :=
  let r := S.src.regular.ctx.wf
  let e := genericMember (B := B) r Simplicial.diagonal
  .betaL e (includeMember (.unionLeft Simplicial.diagonal horn₂₁) (.var 0) e) (S.long l).regular.out
    (overBranch Simplicial.diagonal r (S.long l)) (overBranch Simplicial.diagonal r S.hornBody)
    (overBranch Simplicial.diagonal r (S.meet l))

def rimHorn : TmEq (B.over horn₂₁) (Γ.ps .weaken)
    (frame i j d) (elbow i j) (through P k.openSection) :=
  let r := S.src.regular.ctx.wf
  let e := genericMember (B := B) r horn₂₁
  .betaR e (includeMember (.unionRight Simplicial.diagonal horn₂₁) (.var 0) e) S.hornBody.regular.out
    (overBranch horn₂₁ r (S.long l)) (overBranch horn₂₁ r S.hornBody)
    (overBranch horn₂₁ r (S.meet l))

end Span
end RSTT.Simplicial.Segal.DependentTriangle
