import RezkComparison.BasedFields

/-! RS 10.9 via the contractible total isomorphism family. -/
namespace RSTT.RezkComparison.Internal

open RSTT.Simplicial RSTT.Simplicial.Segal Ordinary

variable {decls : List (Arity sig)} {n m l : Nat}
  {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D E : Ty sig n m} {σ : TSub sig n m l}
  {x y z c d f g h a b u v i j k : Tm sig n m}
  {I : Cube sig} {K : Shape I} {s : Point sig n}

set_option maxRecDepth 4096
set_option maxHeartbeats 750000

section
variable (C : HasType B Γ c (isSegal (A.arrow D))) (U : HasType B Γ d (isSegal D))
    (F : HasType B Γ f (A.arrow D))
include C U F

def presentBased (z : HasType B Γ u (based (A.arrow D) c f)) :
    Σ v : Witness B Γ (pointBased A D d f), BasedMatch B Γ A D f u v.term := by
  let X := F.regular.out.openPi.1
  let S := weakSegal U X
  let G := Derivation.fst z
  let q := presentIso C U F G (basedIso z)
  let i := q.1.typed.expand
  let v := basedIntro S F.expand G.expand i
  let b := basedFst S F.expand G.expand i
  let e := basedSnd S F.expand G.expand i
  let p := (basedSecond v.expandLam.sym).eqConv (homEq (.refl F.expand) b)
  exact ⟨(Derivation.lam X v).witness,
    ⟨b.sym.trans (.fstEq v.expandLam.sym), q.2.trans ((Derivation.fstEq e.sym).trans p)⟩⟩

def collectBased (w : WeakFunext B Γ) (z : HasType B Γ v (pointBased A D d f)) :
    Σ u : Witness B Γ (based (A.arrow D) c f), BasedMatch B Γ A D f u.term v := by
  let X := F.regular.out.openPi.1
  let y := Derivation.fst z.expand
  let G : HasType B Γ (Tm.lam v.expand.fst) (A.arrow D) := Derivation.lam X y
  let j := basedRetarget z.expand y.expandLam.sym
  let r := collectIso C U F G w (.lam X j)
  let t := r.1.typed
  let k := basedIntro C F G t
  let h := basedFst C F G t
  let e := basedSnd C F G t
  let p := compCongr (isoArrow F G e.regular.out.2.1) (isoArrow F G t) (.fstEq e)
  let b := p.trans (r.2.trans (.fstEq j.expandLam))
  exact ⟨k.witness, ⟨h.expandEq.trans y.expandLam,b.eqConv (homEq (.refl F.expand) h.expandEq.sym)⟩⟩

omit U in
def detectBased (w : WeakFunext B Γ) (p : HasType B Γ u (based (A.arrow D) c f))
    (q : HasType B Γ v (based (A.arrow D) c f))
    (a : BasedMatch B Γ A D f u z) (b : BasedMatch B Γ A D f v z) :
    Path B Γ (based (A.arrow D) c f) u v := by
  let X := F.regular.out.openPi.1
  let k := a.target.trans b.target.sym
  let e := (Derivation.piEta (.fst p)).trans
    ((Derivation.lamEq X k).trans (.sym (.piEta (.fst q))))
  let r := b.arrow.eqConv (homEq (.refl F.expand) k.sym)
  let t := Derivation.fst p
  exact basedPath w C F p q e (compDetect (isoArrow F t (basedIso p))
    (isoArrow F t (basedRetarget q e.sym)) (a.arrow.trans r.sym))

def arrowBasedContr (w : WeakFunext B Γ) (h : Witness B Γ (complete D d)) :
    Contr B Γ (based (A.arrow D) c f) := by
  let X := F.regular.out.openPi.1
  let L := basedForm C F
  let R := pointBasedForm U F
  have p := L.newest
  have q := R.newest
  rw [based_sub,Ty.arrow_sub] at p
  rw [pointBased_sub] at q
  let i := presentBased (arrowSegal C L) (weakSegal U L) (F.wkArrow L) p
  let j := collectBased (arrowSegal C R) (weakSegal U R) (F.wkArrow R) (w.wk R) q
  have I : HasType B (Γ.snoc (based (A.arrow D) c f)) i.1.term
      ((pointBased A D d f).sub TSub.shift) := by rw [pointBased_sub]; exact i.1.typed
  have J : HasType B (Γ.snoc (pointBased A D d f)) j.1.term
      ((based (A.arrow D) c f).sub TSub.shift) := by rw [based_sub,Ty.arrow_sub]; exact j.1.typed
  refine bodyRetract L R I J ?_ ?_
  · let t := (TypedSubst.shift L.extend).snoc I
    have b := j.2.sub (X.wk R) t
    have k := J.replace t
    simp only [Judgment.sub,Ty.sub_comp,Tm.sub_comp,TSub.shift_snoc] at b k
    rw [based_sub,Ty.arrow_sub] at k ⊢
    exact detectBased (arrowSegal C L) (F.wkArrow L) (w.wk L) k p b i.2
  · have e := h.wk X
    rw [complete_sub] at e
    exact (w.atFamily .here R.openPi.2).contractPi (applyComplete e F.expand)

end

def arrowComplete (w : WeakFunext B Γ) (X : IsType B Γ A)
    (C : HasType B Γ c (isSegal (A.arrow D))) (U : HasType B Γ d (isSegal D))
    (r : Witness B Γ (complete D d)) :
    Witness B Γ (complete (A.arrow D) c) := by
  let Y := X.arr U.regular.out.openPi.1
  have F := Y.newest
  have h := r.wk Y
  rw [Ty.arrow_sub] at F
  rw [complete_sub] at h
  apply Witness.lam
  rw [Ty.arrow_sub]
  exact arrowBasedContr (arrowSegal C Y) (weakSegal U Y) F (w.wk Y) h

/-- RS 10.9. The full function type is Rezk, with the composition
chosen by the product Segal theorem. -/
def theorem109 (w : WeakFunext B Γ) (X : IsType B Γ A) (r : Witness B Γ (rezk D)) :
    Witness B Γ (rezk (A.arrow D)) := by
  let s := Derivation.fst r.typed
  let t := segalArrow X s w
  have e := Derivation.snd r.typed
  rw [complete_sub,Ty.drop_inst] at e
  refine Witness.pair (rezkForm t.typed.regular.out.openPi.1).openSigma.2 t.typed ?_
  rw [complete_sub,Ty.drop_inst]
  exact arrowComplete w X t.typed s e.witness

end RSTT.RezkComparison.Internal
