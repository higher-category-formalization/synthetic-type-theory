import RezkComparison.Pointwise

/-! RS 10.3. Pointwise invertibility as an equivalence of object types. -/
namespace RSTT.RezkComparison.Internal

open RSTT.Simplicial RSTT.Simplicial.Segal Ordinary

variable {decls : List (Arity sig)} {n m l : Nat}
  {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D E : Ty sig n m} {σ : TSub sig n m l}
  {x y z c d f g h a b u v i j k : Tm sig n m}
  {I : Cube sig} {K : Shape I} {s : Point sig n}

set_option maxRecDepth 4096
set_option maxHeartbeats 750000

/-- Two actual object-language maps, with both inverse equations. -/
structure IsoData (B : Base (Language.mk theory decls) n) (Γ : Ctx sig n m)
    (A D : Ty sig n m) where
  forward : Tm sig n m
  backward : Tm sig n m
  inverse : Inverse B Γ A D forward backward

def IsoData.equiv (r : IsoData B Γ A D) :
    Witness B Γ (A.isEquiv D r.forward) := r.inverse.equiv

def compareProps (w : WeakFunext B Γ) (L : IsType B Γ A) (R : IsType B Γ D)
    (i : Witness B (Γ.snoc A) (D.sub TSub.shift))
    (j : Witness B (Γ.snoc D) (A.sub TSub.shift))
    (p : Contr B (Γ.snoc A) (A.sub TSub.shift))
    (q : Contr B (Γ.snoc D) (D.sub TSub.shift)) :
    IsoData B Γ A D := by
  let k : HasType B Γ i.term.lam (A.arrow D) := .lam L i.typed
  let b : HasType B Γ j.term.lam (D.arrow A) := .lam R j.typed
  exact ⟨_,_,Functions.inverse w k b (p.join ((b.wkArrow L).applyArrow k.expand) L.newest)
    (q.join ((k.wkArrow R).applyArrow b.expand) R.newest)⟩

def pointBi (A D : Ty sig n m) (d f g a : Tm sig n m) : Ty sig n m :=
  .pi A (bi (D.sub TSub.shift) (d.sub TSub.shift) f.expand g.expand
    (component (a.sub TSub.shift) (.var 0)))

theorem pointBi_sub (A D : Ty sig n m) (d f g a : Tm sig n m) (σ : TSub sig n m l) :
    (pointBi A D d f g a).sub σ =
      pointBi (A.sub σ) (D.sub σ) (d.sub σ) (f.sub σ) (g.sub σ) (a.sub σ) := by
  simp only [pointBi,Ty.sub,bi_sub,component_sub,Ty.shift_sub,Tm.shift_sub,Tm.expand_sub]
  rfl

def weakSegal (U : HasType B Γ d (isSegal D)) (X : IsType B Γ A) :
    HasType B (Γ.snoc A) (d.sub TSub.shift) (isSegal (D.sub TSub.shift)) := by
  rw [← isSegal_sub]
  exact U.wk X

def arrowSegal (C : HasType B Γ c (isSegal (A.arrow D))) (T : IsType B Γ E) :
    HasType B (Γ.snoc E) (c.sub TSub.shift)
      (isSegal ((A.sub TSub.shift).arrow (D.sub TSub.shift))) := by
  rw [← Ty.arrow_sub]
  exact weakSegal C T

def pointForm (U : HasType B Γ d (isSegal D)) (e : Edge B Γ (A.arrow D) f g a) :
    IsType B Γ (pointBi A D d f g a) :=
  let X := e.src.regular.out.openPi.1
  .piF X (biForm (weakSegal U X) (atGeneric e))

def pointForward (C : HasType B Γ c (isSegal (A.arrow D))) (U : HasType B Γ d (isSegal D))
    (e : Edge B Γ (A.arrow D) f g a) (r : HasType B Γ v (bi (A.arrow D) c f g a)) :
    Witness B Γ (pointBi A D d f g a) := by
  let X := e.src.regular.out.openPi.1
  have z := r.wk X
  rw [Judgment.sub,bi_sub,Ty.arrow_sub] at z
  let k := common (arrowSegal C X) (arrowWeak e X) z
  exact (k.atArgument (weakSegal U X) X.newest).witness.lam

def pointBackward (w : WeakFunext B Γ) (C : HasType B Γ c (isSegal (A.arrow D)))
    (U : HasType B Γ d (isSegal D)) (e : Edge B Γ (A.arrow D) f g a)
    (r : HasType B Γ v (pointBi A D d f g a)) :
    Witness B Γ (bi (A.arrow D) c f g a) :=
  let X := e.src.regular.out.openPi.1
  let k := common (weakSegal U X) (atGeneric e) r.expand
  let b := k.backward.arrow
  (reflectCommon w C U e (assemble e.tgt e.src b)
    (k.changeInverse (assembleBeta e.tgt e.src b))).witness

def pointContract (w : WeakFunext B Γ) (U : HasType B Γ d (isSegal D))
    (e : Edge B Γ (A.arrow D) f g a) (r : HasType B Γ v (pointBi A D d f g a)) :
    Contr B Γ (pointBi A D d f g a) :=
  let X := e.src.regular.out.openPi.1
  let k := theorem102 (w.wk X) (weakSegal U X) (atGeneric e) r.expand
  (w.atFamily .here (pointForm U e).openPi.2).contractPi k

/-- RS 10.3 for an ordinary indexing type. -/
def theorem103 (w : WeakFunext B Γ) (C : HasType B Γ c (isSegal (A.arrow D)))
    (U : HasType B Γ d (isSegal D)) (e : Edge B Γ (A.arrow D) f g a) :
    IsoData B Γ (bi (A.arrow D) c f g a) (pointBi A D d f g a) := by
  let L := biForm C e
  let R := pointForm U e
  have p := L.newest
  have q := R.newest
  rw [bi_sub,Ty.arrow_sub] at p
  rw [pointBi_sub] at q
  refine compareProps w L R ?_ ?_ ?_ ?_
  · rw [pointBi_sub]
    exact pointForward (arrowSegal C L) (weakSegal U L) (arrowWeak e L) p
  · rw [bi_sub,Ty.arrow_sub]
    exact pointBackward (w.wk R) (arrowSegal C R) (weakSegal U R) (arrowWeak e R) q
  · rw [bi_sub,Ty.arrow_sub]
    exact theorem102 (w.wk L) (arrowSegal C L) (arrowWeak e L) p
  · rw [pointBi_sub]
    exact pointContract (w.wk R) (weakSegal U R) (arrowWeak e R) q

end RSTT.RezkComparison.Internal
