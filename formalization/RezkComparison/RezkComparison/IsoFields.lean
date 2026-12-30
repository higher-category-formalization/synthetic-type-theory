import RezkComparison.PointwiseIso

/-! Comparing isomorphisms via judgmental equality of their first fields. -/
namespace RSTT.RezkComparison.Internal

open RSTT.Simplicial RSTT.Simplicial.Segal Ordinary

variable {decls : List (Arity sig)} {n m l : Nat}
  {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D E : Ty sig n m} {σ : TSub sig n m l}
  {x y z c d f g h a b u v i j k : Tm sig n m}
  {I : Cube sig} {K : Shape I} {s : Point sig n}

set_option maxRecDepth 4096
set_option maxHeartbeats 750000

def isoArrow (p : HasType B Γ x A) (q : HasType B Γ y A)
    (z : HasType B Γ v (isos A c x y)) : Edge B Γ A x y v.fst :=
  ⟨p,q,.fst z⟩

def isoData (z : HasType B Γ v (isos A c x y)) :
    HasType B Γ v.snd (bi A c x y v.fst) := by
  have h := Derivation.snd z
  rw [bi_sub,Ty.drop_inst,Tm.drop_inst,Tm.drop_inst,Tm.drop_inst] at h
  exact h

def introIsoBeta (s : HasType B Γ c (isSegal A)) (e : Edge B Γ A x y f)
    (k : HasType B Γ a (bi A c x y f)) :
    TmEq B Γ (.fst (.pair f a)) f (hom A x y) :=
  .fstBeta e.arrow.regular.out (isosForm s e.src e.tgt).openSigma.2 e.arrow
    (by rw [bi_sub,Ty.drop_inst,Tm.drop_inst,Tm.drop_inst,Tm.drop_inst]; exact k)

def pairPathEq {P : Ty sig n (m+1)}
    (r : HasType B Γ u (.sigma A P)) (t : HasType B Γ v (.sigma A P))
    (e : TmEq B Γ u.fst v.fst A)
    (p : Path B Γ (P.sub (TSub.one u.fst)) u.snd v.snd) :
    Path B Γ (.sigma A P) u v := by
  let h := r.regular.out.openSigma.2
  let l := Total.fixedPair h (.fst r) p
  let j := h.pairCongr e (.refl p.typed.regular.out.openPath.2.2)
  exact l.changeEnds (.sym (.sigmaEta r)) (j.trans (.sym (.sigmaEta t)))

def isoPath (w : WeakFunext B Γ) (s : HasType B Γ c (isSegal A))
    (p : HasType B Γ x A) (q : HasType B Γ y A)
    (r : HasType B Γ u (isos A c x y)) (t : HasType B Γ v (isos A c x y))
    (e : TmEq B Γ u.fst v.fst (hom A x y)) :
    Path B Γ (isos A c x y) u v := by
  let h := (isosForm s p q).openSigma.2
  let a := Derivation.snd r
  let b := (Derivation.snd t).conv (.tySym (h.fiberEq e))
  refine pairPathEq r t e (Witness.join ?_ a b)
  rw [bi_sub,Ty.drop_inst,Tm.drop_inst,Tm.drop_inst,Tm.drop_inst]
  exact theorem102 w s (isoArrow p q r) (isoData r)

def compAt (a : Tm sig n m) : Tm sig n (m+1) :=
  component (a.sub TSub.shift) (.var 0)

theorem compAt_sub (a : Tm sig n m) (σ : TSub sig n m l) :
    (compAt a).sub (TSub.lift σ) = compAt (a.sub σ) := by
  rw [compAt,component_sub,Tm.shift_sub]
  rfl

def compCongr (u : Edge B Γ (A.arrow D) f g a) (v : Edge B Γ (A.arrow D) f g b)
    (e : TmEq B Γ a b (hom (A.arrow D) f g)) :
    TmEq B (Γ.snoc A) (compAt a) (compAt b) (hom (D.sub TSub.shift) f.expand g.expand) :=
  (componentsBeta u).sym.trans
    ((((theorem63 u.src u.tgt).forward.arrowCongr e).expandEq).trans (componentsBeta v))

def compDetect (u : Edge B Γ (A.arrow D) f g a) (v : Edge B Γ (A.arrow D) f g b)
    (e : TmEq B (Γ.snoc A) (compAt a) (compAt b) (hom (D.sub TSub.shift) f.expand g.expand)) :
    TmEq B Γ a b (hom (A.arrow D) f g) :=
  let t := theorem63 u.src u.tgt
  let ea := Derivation.piEta (t.forward.applyArrow u.arrow)
  let eb := Derivation.piEta (t.forward.applyArrow v.arrow)
  let p := Derivation.lamEq u.src.regular.out.openPi.1
    ((componentsBeta u).trans (e.trans (componentsBeta v).sym))
  (t.forward.cancelAt t.backward t.left u.arrow).sym.trans
    ((t.backward.arrowCongr (ea.trans (p.trans eb.sym))).trans
      (t.forward.cancelAt t.backward t.left v.arrow))

theorem expand_snoc (f : Tm sig n m) (σ : TSub sig n m l) (x : Tm sig n l) :
    f.expand.sub (TSub.snoc σ x) = .app (f.sub σ) x := by
  rw [Tm.expand,Tm.sub,Tm.sub_comp,TSub.shift_snoc]
  rfl

def pointIso (A D : Ty sig n m) (d f g : Tm sig n m) : Ty sig n m :=
  .pi A (isos (D.sub TSub.shift) (d.sub TSub.shift) f.expand g.expand)

theorem pointIso_sub (A D : Ty sig n m) (d f g : Tm sig n m) (σ : TSub sig n m l) :
    (pointIso A D d f g).sub σ =
      pointIso (A.sub σ) (D.sub σ) (d.sub σ) (f.sub σ) (g.sub σ) := by
  rw [pointIso,Ty.sub,isos_sub,Ty.shift_sub,Tm.shift_sub,Tm.expand_sub,Tm.expand_sub]
  rfl

def pointIsoForm (U : HasType B Γ d (isSegal D))
    (F : HasType B Γ f (A.arrow D)) (G : HasType B Γ g (A.arrow D)) :
    IsType B Γ (pointIso A D d f g) :=
  let t := F.regular.out.openPi.1
  .piF t (isosForm (weakSegal U t) F.expand G.expand)

abbrev Match (B : Base (Language.mk theory decls) n) (Γ : Ctx sig n m) (A D : Ty sig n m)
    (f g u v : Tm sig n m) :=
  TmEq B (Γ.snoc A) (compAt u.fst) v.expand.fst (hom (D.sub TSub.shift) f.expand g.expand)

def matchSub (X : IsType B Γ A) (h : Match B Γ A D f g u v) (t : TypedSubst B Γ Δ σ) :
    Match B Δ (A.sub σ) (D.sub σ) (f.sub σ) (g.sub σ) (u.sub σ) (v.sub σ) := by
  let a : IsType B Δ (A.sub σ) := X.replace t
  have e := h.replaceEq (t.lift a.extend (.tyRefl a))
  simp only [compAt_sub,Tm.sub,Tm.expand_sub,hom_sub,Ty.shift_sub] at e
  exact e

end RSTT.RezkComparison.Internal
