import RezkComparison.ShapePointwise

/-! Invertibility over a shape. Ordinary weak funext is localized to the two base contexts. -/
namespace RSTT.RezkComparison.Internal

open RSTT.Simplicial RSTT.Simplicial.Segal Ordinary

variable {decls : List (Arity sig)} {n m l : Nat}
  {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D E : Ty sig n m} {σ : TSub sig n m l}
  {x y z c d f g h a b u v i j k : Tm sig n m}
  {I : Cube sig} {K : Shape I} {s : Point sig n}

set_option maxRecDepth 4096
set_option maxHeartbeats 750000

namespace Shapes

def pointBi (K : Shape I) (D : Ty sig n m) (d f g a : Tm sig n m) : Ty sig n m :=
  .shapePi K (bi (D.ps .weaken) (d.ps .weaken) f.openSection g.openSection
    (shapeComponent (a.ps .weaken) (.var 0)))

theorem pointBi_sub (K : Shape I) (D : Ty sig n m) (d f g a : Tm sig n m) (σ : TSub sig n m l) :
    (pointBi K D d f g a).sub σ =
      pointBi K (D.sub σ) (d.sub σ) (f.sub σ) (g.sub σ) (a.sub σ) := by
  simp only [pointBi,Ty.shapePi,Ty.sub,Tm.sub,bi_sub,component_sub,Ty.mixed,Tm.mixed,Tm.openSection_sub]

def diagramSegal (C : HasType B Γ c (isSegal (.diagram K D))) (T : IsType B Γ E) :
    HasType B (Γ.snoc E) (c.sub TSub.shift)
      (isSegal (.diagram K (D.sub TSub.shift))) := by
  rw [← Ty.diagram_sub]
  exact weakSegal C T

def pointForm (U : HasType B Γ d (isSegal D)) (e : Edge B Γ (.diagram K D) f g a) :
    IsType B Γ (pointBi K D d f g a) :=
  (emptyData e.src.regular.ctx (biForm (overSegal K U) (generic e))).form

def pointForward (C : HasType B Γ c (isSegal (.diagram K D))) (U : HasType B Γ d (isSegal D))
    (e : Edge B Γ (.diagram K D) f g a) (r : HasType B Γ v (bi (.diagram K D) c f g a)) :
    Witness B Γ (pointBi K D d f g a) := by
  let t := e.src.regular.ctx
  have z := r.rebase (.enter t.wf K)
  rw [Judgment.ps,bi_ps,Ty.diagram_ps] at z
  let k := common (diagramSegalOver C) (overDiagram e) z
  let i := atArgument k (overSegal K U) (.var 0) (genericMember t.wf K)
  exact (Derivation.shapeLam t i.witness.typed).witness

def pointBackward (w : Relative.Funext B Γ (.empty I) K)
    (C : HasType B Γ c (isSegal (.diagram K D)))
    (U : HasType B Γ d (isSegal D)) (e : Edge B Γ (.diagram K D) f g a)
    (r : HasType B Γ v (pointBi K D d f g a)) :
    Witness B Γ (bi (.diagram K D) c f g a) :=
  let k := common (overSegal K U) (generic e) r.openSection
  let b := k.backward.arrow
  (reflectCommon w C U e (assemble e.tgt e.src b)
    (k.changeInverse (assembleBeta e.tgt e.src b))).witness

def pointContract (w : Relative.Funext B Γ (.empty I) K)
    (o : WeakFunext (B.over K) (Γ.ps .weaken)) (U : HasType B Γ d (isSegal D))
    (e : Edge B Γ (.diagram K D) f g a) (r : HasType B Γ v (pointBi K D d f g a)) :
    Contr B Γ (pointBi K D d f g a) :=
  let k := theorem102 o (overSegal K U) (generic e) r.openSection
  let z := (pointForm U e).openExt
  z.contract (w.atFamily .here z) k

def insideWeak (o : WeakFunext (B.over K) (Γ.ps .weaken)) (t : IsType B Γ A) :
    WeakFunext (B.over K) ((Γ.snoc A).ps .weaken) :=
  o.wk (t.rebase (.enter t.regular.ctx.wf K))

/-- RS 10.3 with a shape as index. -/
def theorem103 (w : WeakFunext B Γ) (r : Relative.Funext B Γ (.empty I) K)
    (o : WeakFunext (B.over K) (Γ.ps .weaken))
    (C : HasType B Γ c (isSegal (.diagram K D)))
    (U : HasType B Γ d (isSegal D)) (e : Edge B Γ (.diagram K D) f g a) :
    IsoData B Γ (bi (.diagram K D) c f g a) (pointBi K D d f g a) := by
  let L := biForm C e
  let R := pointForm U e
  have p := L.newest
  have q := R.newest
  rw [bi_sub,Ty.diagram_sub] at p
  rw [pointBi_sub] at q
  refine compareProps w L R ?_ ?_ ?_ ?_
  · rw [pointBi_sub]
    exact pointForward (diagramSegal C L) (weakSegal U L) (diagramWeak e L) p
  · rw [bi_sub,Ty.diagram_sub]
    exact pointBackward (weak r R) (diagramSegal C R) (weakSegal U R) (diagramWeak e R) q
  · rw [bi_sub,Ty.diagram_sub]
    exact theorem102 (w.wk L) (diagramSegal C L) (diagramWeak e L) p
  · rw [pointBi_sub]
    exact pointContract (weak r R) (insideWeak o R) (weakSegal U R) (diagramWeak e R) q

end Shapes
end RSTT.RezkComparison.Internal
