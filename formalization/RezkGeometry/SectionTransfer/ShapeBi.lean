import SectionTransfer.LocalInverses

/-! RS 10.3 over the shape in each legal environment. -/
namespace RSTT.Simplicial.Split.External.Real
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open RSTT.RezkComparison Internal
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {L : Open.Profile} {M : Open.Model.{u} L} {n m l : Nat}
  {B : Base (language L) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D E : Ty sig n m} {σ : TSub sig n m l}
  {x y z c d f g h a b u v i j k : Tm sig n m}
  {I : Cube sig} {K : Shape I} {s : Point sig n}

namespace Shapes

open Internal.Shapes

theorem componentPath (u : Edge B Γ (.diagram K D) f g a) (v : Edge B Γ (.diagram K D) f g b)
    (p : Ordinary.Path (B.over K) (Γ.ps .weaken) (hom (D.ps .weaken) f.openSection g.openSection)
      (compAt a) (compAt b)) :
    Real M B Γ (.path (hom (.diagram K D) f g) a b) :=
  let e := theorem63Shape u.src u.tgt
  let i := e.forward.applyArrow u.arrow
  let j := e.forward.applyArrow v.arrow
  let z := p.changeEnds (componentsBeta u).sym (componentsBeta v).sym
  ends (actPath e.backward i j (shapeExt i j (ofTerm z.typed)))
    (e.forward.cancelAt e.backward e.left u.arrow) (e.forward.cancelAt e.backward e.left v.arrow)

theorem liftCommon (C : HasType B Γ c (isSegal (.diagram K D))) (U : HasType B Γ d (isSegal D))
    (F : Edge B Γ (.diagram K D) f g a) (G : Edge B Γ (.diagram K D) g f b)
    (r : Common (B.over K) (Γ.ps .weaken) (D.ps .weaken) (d.ps .weaken)
      f.openSection g.openSection (compAt a) (compAt b)) :
    Real M B Γ (bi (.diagram K D) c f g a) := by
  let s := diagramSegalOver C
  let t := overSegal K U
  let p := overDiagram F
  let q := overDiagram G
  let k := genericMember (B := B) F.src.regular.ctx.wf K
  refine commonWitness C F G (componentPath (composeEdge C F G) (idEdge F.src) ?_)
    (componentPath (composeEdge C G F) (idEdge F.tgt) ?_)
  · rw [Internal.Shapes.compAt,Internal.Shapes.compAt,identity_ps]
    exact (theorem65Shape s t p q (.var 0) k).concat (r.gf.concat
      (shapeComponentIdentity p.src (.var 0) k).sym.toPath)
  · rw [Internal.Shapes.compAt,Internal.Shapes.compAt,identity_ps]
    exact (theorem65Shape s t q p (.var 0) k).concat (r.fg.concat
      (shapeComponentIdentity q.src (.var 0) k).sym.toPath)

theorem liftAt (C : HasType B Γ c (isSegal (.diagram K D))) (U : HasType B Γ d (isSegal D))
    (e : Edge B Γ (.diagram K D) f g a) (r : HasType B Γ v (pointBi K D d f g a)) :
    Real M B Γ (bi (.diagram K D) c f g a) :=
  let k := common (overSegal K U) (Internal.Shapes.generic e) r.openSection
  let b := k.backward.arrow
  liftCommon C U e (assemble e.tgt e.src b) (k.changeInverse (assembleBeta e.tgt e.src b))

theorem recover (C : HasType B Γ c (isSegal (.diagram K D))) (U : HasType B Γ d (isSegal D))
    (e : Edge B Γ (.diagram K D) f g a) :
    Real M B Γ ((pointBi K D d f g a).arrow (bi (.diagram K D) c f g a)) := by
  let t := pointForm U e
  have p := t.newest
  rw [Internal.Shapes.pointBi_sub] at p
  refine abstractPi t ?_
  rw [bi_sub,Ty.diagram_sub]
  exact liftAt (diagramSegal C t) (weakSegal U t) (diagramWeak e t) p

theorem recoverEdges (C : HasType B Γ c (isSegal (.diagram K D))) (U : HasType B Γ d (isSegal D))
    (F : HasType B Γ f (.diagram K D)) (G : HasType B Γ g (.diagram K D)) :
    Real M B Γ (reflects K D c d f g) := by
  let t := homForm F G
  have a := t.newest
  rw [hom_sub,Ty.diagram_sub] at a
  exact abstractPi t (recover (diagramSegal C t) (weakSegal U t) ⟨wkDiagram F t,wkDiagram G t,a⟩)

theorem recoverAll (C : HasType B Γ c (isSegal (.diagram K D))) (U : HasType B Γ d (isSegal D))
    (F : HasType B Γ f (.diagram K D)) :
    Real M B Γ (reflectsAll K D c d f) := by
  let t := F.regular.out
  have g := t.newest
  rw [Ty.diagram_sub] at g
  exact abstractPi t (recoverEdges (diagramSegal C t) (weakSegal U t) (wkDiagram F t) g)

theorem pointContr (U : HasType B Γ d (isSegal D)) (e : Edge B Γ (.diagram K D) f g a)
    (r : HasType B Γ v (pointBi K D d f g a)) : Real M B Γ (pointBi K D d f g a).isContr := by
  let t := (pointForm U e).openExt
  let k := inverseContr (M := M) (overSegal K U) (Internal.Shapes.generic e) r.openSection
  let h := emptyData t.ctx t.family.isContr
  exact useArrow h.form t.form.isContr (relative46 t) (abstractEmpty h k)

def evaluation (C : HasType B Γ c (isSegal (.diagram K D))) (U : HasType B Γ d (isSegal D))
    (e : Edge B Γ (.diagram K D) f g a) :
    Witness B Γ ((bi (.diagram K D) c f g a).arrow (pointBi K D d f g a)) := by
  let t := biForm C e
  have p := t.newest
  rw [bi_sub,Ty.diagram_sub] at p
  apply Witness.lam
  rw [Internal.Shapes.pointBi_sub]
  exact pointForward (diagramSegal C t) (weakSegal U t) (diagramWeak e t) p

theorem theorem103 (C : HasType B Γ c (isSegal (.diagram K D))) (U : HasType B Γ d (isSegal D))
    (e : Edge B Γ (.diagram K D) f g a) :
    Real M B Γ ((bi (.diagram K D) c f g a).isEquiv (pointBi K D d f g a) (evaluation C U e).term) := by
  refine general103 (evaluation C U e).typed (biForm C e) (pointForm U e) (recover C U e) ?_ ?_
  · intro l Δ σ x t z
    have s := C.replace t
    have i := e.sub t
    rw [Judgment.sub,isSegal_sub,Ty.diagram_sub] at s
    rw [Ty.diagram_sub] at i
    rw [bi_sub,Ty.diagram_sub] at z ⊢
    exact inverseContr s i z
  · intro l Δ σ x t z
    have s := U.replace t
    have i := e.sub t
    rw [Judgment.sub,isSegal_sub] at s
    rw [Ty.diagram_sub] at i
    rw [Internal.Shapes.pointBi_sub] at z ⊢
    exact pointContr s i z

end Shapes
end
end RSTT.Simplicial.Split.External.Real
