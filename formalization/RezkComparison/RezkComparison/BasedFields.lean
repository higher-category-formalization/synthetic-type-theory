import RezkComparison.IsoExt

/-! Fields of the total isomorphism family, and a retraction up to paths. -/
namespace RSTT.RezkComparison.Internal

open RSTT.Simplicial RSTT.Simplicial.Segal Ordinary

variable {decls : List (Arity sig)} {n m l : Nat}
  {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D E : Ty sig n m} {σ : TSub sig n m l}
  {x y z c d f g h a b u v i j k : Tm sig n m}
  {I : Cube sig} {K : Shape I} {s : Point sig n}

set_option maxRecDepth 4096
set_option maxHeartbeats 750000

def basedForm (s : HasType B Γ c (isSegal A)) (p : HasType B Γ x A) :
    IsType B Γ (based A c x) := .sigmaF p.regular.out (fromForm s p)

def basedIso (z : HasType B Γ u (based A c x)) :
    HasType B Γ u.snd (isos A c x u.fst) := by
  rw [← fromObj_inst]
  exact .snd z

def basedIntro (s : HasType B Γ c (isSegal A)) (p : HasType B Γ x A) (q : HasType B Γ y A)
    (z : HasType B Γ v (isos A c x y)) : HasType B Γ (.pair y v) (based A c x) :=
  .pair p.regular.out (fromForm s p) q (by rw [fromObj_inst]; exact z)

def basedFst (s : HasType B Γ c (isSegal A)) (p : HasType B Γ x A) (q : HasType B Γ y A)
    (z : HasType B Γ v (isos A c x y)) : TmEq B Γ (.fst (.pair y v)) y A :=
  .fstBeta p.regular.out (fromForm s p) q (by rw [fromObj_inst]; exact z)

def basedSnd (s : HasType B Γ c (isSegal A)) (p : HasType B Γ x A) (q : HasType B Γ y A)
    (z : HasType B Γ v (isos A c x y)) :
    TmEq B Γ (.snd (.pair y v)) v (isos A c x y) := by
  rw [← fromObj_inst]
  exact Derivation.sndBetaOf (fromForm s p) q (by rw [fromObj_inst]; exact z)

def basedRetarget (z : HasType B Γ v (based A c x)) (e : TmEq B Γ v.fst y A) :
    HasType B Γ v.snd (isos A c x y) := by
  rw [← fromObj_inst]
  exact (Derivation.snd z).conv (z.regular.out.openSigma.2.fiberEq e)

def basedPath (w : WeakFunext B Γ) (s : HasType B Γ c (isSegal A)) (p : HasType B Γ x A)
    (q : HasType B Γ u (based A c x)) (r : HasType B Γ v (based A c x))
    (e : TmEq B Γ u.fst v.fst A) (k : TmEq B Γ u.snd.fst v.snd.fst (hom A x u.fst)) :
    Path B Γ (based A c x) u v := by
  refine pairPathEq q r e ?_
  rw [fromObj_inst]
  exact isoPath w s p (.fst q) (basedIso q) (basedRetarget r e.sym) k

def basedSecond (e : TmEq B Γ u v (based A c x)) :
    TmEq B Γ u.snd.fst v.snd.fst (hom A x u.fst) := by
  have h := e.sndCongr
  rw [fromObj_inst] at h
  exact .fstEq h

def bodyRetract {i j : Tm sig n (m+1)} (L : IsType B Γ A) (R : IsType B Γ D)
    (I : HasType B (Γ.snoc A) i (D.sub TSub.shift))
    (J : HasType B (Γ.snoc D) j (A.sub TSub.shift))
    (p : Path B (Γ.snoc A) (A.sub TSub.shift) (j.sub (TSub.snoc TSub.shift i)) (.var 0))
    (h : Contr B Γ D) : Contr B Γ A := by
  let f : HasType B Γ i.lam (A.arrow D) := .lam L I
  let g : HasType B Γ j.lam (D.arrow A) := .lam R J
  have e := J.expandLam.replaceEq ((TypedSubst.shift L.extend).snoc I)
  rw [expand_snoc,Ty.sub_comp,TSub.shift_snoc] at e
  exact contractRetract f g (p.changeEnds
    (((g.wkArrow L).arrowCongr I.expandLam).trans e).sym (.refl L.newest)) h

def pointBased (A D : Ty sig n m) (d f : Tm sig n m) : Ty sig n m :=
  .pi A (based (D.sub TSub.shift) (d.sub TSub.shift) f.expand)

theorem pointBased_sub (A D : Ty sig n m) (d f : Tm sig n m) (σ : TSub sig n m l) :
    (pointBased A D d f).sub σ =
      pointBased (A.sub σ) (D.sub σ) (d.sub σ) (f.sub σ) := by
  rw [pointBased,Ty.sub,based_sub,Ty.shift_sub,Tm.shift_sub,Tm.expand_sub]
  rfl

def pointBasedForm (U : HasType B Γ d (isSegal D)) (F : HasType B Γ f (A.arrow D)) :
    IsType B Γ (pointBased A D d f) :=
  let t := F.regular.out.openPi.1
  .piF t (basedForm (weakSegal U t) F.expand)

structure BasedMatch (B : Base (Language.mk theory decls) n) (Γ : Ctx sig n m) (A D : Ty sig n m)
    (f u v : Tm sig n m) where
  target : TmEq B (Γ.snoc A) u.fst.expand v.expand.fst (D.sub TSub.shift)
  arrow : TmEq B (Γ.snoc A) (compAt u.snd.fst) v.expand.snd.fst
    (hom (D.sub TSub.shift) f.expand u.fst.expand)

def BasedMatch.sub (h : BasedMatch B Γ A D f u v) (X : IsType B Γ A)
    (t : TypedSubst B Γ Δ σ) :
    BasedMatch B Δ (A.sub σ) (D.sub σ) (f.sub σ) (u.sub σ) (v.sub σ) := by
  let a : IsType B Δ (A.sub σ) := X.replace t
  let b := t.lift (A := A) a.extend (.tyRefl a)
  have q := h.target.replaceEq b
  have k := h.arrow.replaceEq b
  simp only [compAt_sub,Tm.sub,Tm.expand_sub,hom_sub,Ty.shift_sub] at q k
  exact ⟨q,k⟩

end RSTT.RezkComparison.Internal
