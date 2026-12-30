import SectionTransfer.LocalInverses

/-! RS 10.3 with all local assumptions interpreted by the open model. -/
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

theorem componentPath (u : Edge B Γ (A.arrow D) f g a) (v : Edge B Γ (A.arrow D) f g b)
    (p : Ordinary.Path B (Γ.snoc A) (hom (D.sub TSub.shift) f.expand g.expand)
      (component (a.sub TSub.shift) (.var 0)) (component (b.sub TSub.shift) (.var 0))) :
    Real M B Γ (.path (hom (A.arrow D) f g) a b) :=
  let e := theorem63 u.src u.tgt
  let i := e.forward.applyArrow u.arrow
  let j := e.forward.applyArrow v.arrow
  let z := p.changeEnds (componentsBeta u).sym (componentsBeta v).sym
  ends (actPath e.backward i j (ext i j (ofTerm z.typed)))
    (e.forward.cancelAt e.backward e.left u.arrow) (e.forward.cancelAt e.backward e.left v.arrow)

theorem liftCommon (C : HasType B Γ c (isSegal (A.arrow D))) (U : HasType B Γ d (isSegal D))
    (F : Edge B Γ (A.arrow D) f g a) (G : Edge B Γ (A.arrow D) g f b)
    (r : Common B (Γ.snoc A) (D.sub TSub.shift) (d.sub TSub.shift)
      f.expand g.expand (compAt a) (compAt b)) :
    Real M B Γ (bi (A.arrow D) c f g a) := by
  let X := F.src.regular.out.openPi.1
  let s := arrowSegal C X
  let t := weakSegal U X
  let p := arrowWeak F X
  let q := arrowWeak G X
  refine commonWitness C F G (componentPath (composeEdge C F G) (idEdge F.src) ?_)
    (componentPath (composeEdge C G F) (idEdge F.tgt) ?_)
  · rw [comp_sub,identity_sub]
    exact (theorem65 s t p q X.newest).concat (r.gf.concat
      (componentIdentity p.src X.newest).sym.toPath)
  · rw [comp_sub,identity_sub]
    exact (theorem65 s t q p X.newest).concat (r.fg.concat
      (componentIdentity q.src X.newest).sym.toPath)

theorem liftAt (C : HasType B Γ c (isSegal (A.arrow D))) (U : HasType B Γ d (isSegal D))
    (e : Edge B Γ (A.arrow D) f g a) (r : HasType B Γ v (pointBi A D d f g a)) :
    Real M B Γ (bi (A.arrow D) c f g a) :=
  let X := e.src.regular.out.openPi.1
  let k := common (weakSegal U X) (atGeneric e) r.expand
  let b := k.backward.arrow
  liftCommon C U e (assemble e.tgt e.src b) (k.changeInverse (assembleBeta e.tgt e.src b))

theorem recover (C : HasType B Γ c (isSegal (A.arrow D))) (U : HasType B Γ d (isSegal D))
    (e : Edge B Γ (A.arrow D) f g a) :
    Real M B Γ ((pointBi A D d f g a).arrow (bi (A.arrow D) c f g a)) := by
  let t := pointForm U e
  have p := t.newest
  rw [pointBi_sub] at p
  refine abstractPi t ?_
  rw [bi_sub,Ty.arrow_sub]
  exact liftAt (arrowSegal C t) (weakSegal U t) (arrowWeak e t) p

theorem recoverEdges (C : HasType B Γ c (isSegal (A.arrow D))) (U : HasType B Γ d (isSegal D))
    (F : HasType B Γ f (A.arrow D)) (G : HasType B Γ g (A.arrow D)) :
    Real M B Γ (reflects A D c d f g) := by
  let t := homForm F G
  have a := t.newest
  rw [hom_sub,Ty.arrow_sub] at a
  exact abstractPi t (recover (arrowSegal C t) (weakSegal U t) ⟨F.wkArrow t,G.wkArrow t,a⟩)

theorem recoverAll (C : HasType B Γ c (isSegal (A.arrow D))) (U : HasType B Γ d (isSegal D))
    (F : HasType B Γ f (A.arrow D)) :
    Real M B Γ (reflectsAll A D c d f) := by
  let t := F.regular.out
  have g := t.newest
  rw [Ty.arrow_sub] at g
  exact abstractPi t (recoverEdges (arrowSegal C t) (weakSegal U t) (F.wkArrow t) g)

theorem pointContr (U : HasType B Γ d (isSegal D)) (e : Edge B Γ (A.arrow D) f g a)
    (r : HasType B Γ v (pointBi A D d f g a)) : Real M B Γ (pointBi A D d f g a).isContr := by
  let X := e.src.regular.out.openPi.1
  let P := (pointForm U e).openPi.2
  exact useArrow (.piF X P.isContr) (pointForm U e).isContr (weak P)
    (abstractPi X (inverseContr (weakSegal U X) (atGeneric e) r.expand))

def evaluation (C : HasType B Γ c (isSegal (A.arrow D))) (U : HasType B Γ d (isSegal D))
    (e : Edge B Γ (A.arrow D) f g a) :
    Witness B Γ ((bi (A.arrow D) c f g a).arrow (pointBi A D d f g a)) := by
  let t := biForm C e
  have p := t.newest
  rw [bi_sub,Ty.arrow_sub] at p
  apply Witness.lam
  rw [pointBi_sub]
  exact pointForward (arrowSegal C t) (weakSegal U t) (arrowWeak e t) p

theorem theorem103 (C : HasType B Γ c (isSegal (A.arrow D))) (U : HasType B Γ d (isSegal D))
    (e : Edge B Γ (A.arrow D) f g a) :
    Real M B Γ ((bi (A.arrow D) c f g a).isEquiv (pointBi A D d f g a) (evaluation C U e).term) := by
  refine general103 (evaluation C U e).typed (biForm C e) (pointForm U e) (recover C U e) ?_ ?_
  · intro l Δ σ x t z
    have s := C.replace t
    have i := e.sub t
    rw [Judgment.sub,isSegal_sub,Ty.arrow_sub] at s
    rw [Ty.arrow_sub] at i
    rw [bi_sub,Ty.arrow_sub] at z ⊢
    exact inverseContr s i z
  · intro l Δ σ x t z
    have s := U.replace t
    have i := e.sub t
    rw [Judgment.sub,isSegal_sub] at s
    rw [Ty.arrow_sub] at i
    rw [pointBi_sub] at z ⊢
    exact pointContr s i z

end
end RSTT.Simplicial.Split.External.Real
