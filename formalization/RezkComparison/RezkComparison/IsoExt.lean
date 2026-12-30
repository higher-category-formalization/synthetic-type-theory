import RezkComparison.IsoFields

/-! RS 10.4. Both directions preserve the underlying arrows by computation. -/
namespace RSTT.RezkComparison.Internal

open RSTT.Simplicial RSTT.Simplicial.Segal Ordinary

variable {decls : List (Arity sig)} {n m l : Nat}
  {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D E : Ty sig n m} {σ : TSub sig n m l}
  {x y z c d f g h a b u v i j k : Tm sig n m}
  {I : Cube sig} {K : Shape I} {s : Point sig n}

set_option maxRecDepth 4096
set_option maxHeartbeats 750000

def retargetBi (z : HasType B Γ v (isos A c x y))
    (eq : TmEq B Γ v.fst a (hom A x y)) :
    HasType B Γ v.snd (bi A c x y a) := by
  have e := (Derivation.snd z).conv (z.regular.out.openSigma.2.fiberEq eq)
  rw [bi_sub,Ty.drop_inst,Tm.drop_inst,Tm.drop_inst,Tm.drop_inst] at e
  exact e

section
variable (C : HasType B Γ c (isSegal (A.arrow D))) (U : HasType B Γ d (isSegal D))
    (F : HasType B Γ f (A.arrow D)) (G : HasType B Γ g (A.arrow D))
include C U F G

def presentIso (z : HasType B Γ u (isos (A.arrow D) c f g)) :
    Σ v : Witness B Γ (pointIso A D d f g), Match B Γ A D f g u v.term := by
  let t := F.regular.out.openPi.1
  let a := isoArrow F G z
  let q := (pointForward C U a (isoData z)).typed.expand
  let r := introIso (weakSegal U t) (atGeneric a) q
  exact ⟨(Derivation.lam t r).witness,
    (introIsoBeta (weakSegal U t) (atGeneric a) q).sym.trans (.fstEq r.expandLam.sym)⟩

def collectIso (w : WeakFunext B Γ) (z : HasType B Γ v (pointIso A D d f g)) :
    Σ u : Witness B Γ (isos (A.arrow D) c f g), Match B Γ A D f g u.term v := by
  let t := F.regular.out.openPi.1
  let p := Derivation.fst z.expand
  let a := assemble F G p
  let r := assembleBeta F G p
  let k := pointBackward w C U a (.lam t (retargetBi z.expand r.sym))
  let y := introIso C a k.typed
  exact ⟨y.witness,(compCongr (isoArrow F G y) a (introIsoBeta C a k.typed)).trans r⟩

def giveIso :
    Σ i : Witness B Γ ((isos (A.arrow D) c f g).arrow (pointIso A D d f g)),
      Match B (Γ.snoc (isos (A.arrow D) c f g)) (A.sub TSub.shift) (D.sub TSub.shift)
        (f.sub TSub.shift) (g.sub TSub.shift) (.var 0) i.term.expand := by
  let L := isosForm C F G
  have h := L.newest
  rw [isos_sub,Ty.arrow_sub] at h
  let k := presentIso (arrowSegal C L) (weakSegal U L) (F.wkArrow L) (G.wkArrow L) h
  have r : HasType B (Γ.snoc (isos (A.arrow D) c f g)) k.1.term ((pointIso A D d f g).sub TSub.shift) := by
    rw [pointIso_sub]
    exact k.1.typed
  refine ⟨(Derivation.lam L r).witness,?_⟩
  have e := r.expandLam
  rw [pointIso_sub] at e
  exact k.2.trans (.fstEq e.sym.expandEq)

def takeIso (w : WeakFunext B Γ) :
    Σ i : Witness B Γ ((pointIso A D d f g).arrow (isos (A.arrow D) c f g)),
      Match B (Γ.snoc (pointIso A D d f g)) (A.sub TSub.shift) (D.sub TSub.shift)
        (f.sub TSub.shift) (g.sub TSub.shift) i.term.expand (.var 0) := by
  let R := pointIsoForm U F G
  have h := R.newest
  rw [pointIso_sub] at h
  let k := collectIso (arrowSegal C R) (weakSegal U R) (F.wkArrow R) (G.wkArrow R) (w.wk R) h
  have r : HasType B (Γ.snoc (pointIso A D d f g)) k.1.term ((isos (A.arrow D) c f g).sub TSub.shift) := by
    rw [isos_sub,Ty.arrow_sub]
    exact k.1.typed
  refine ⟨(Derivation.lam R r).witness,?_⟩
  have e := r.expandLam
  rw [isos_sub,Ty.arrow_sub] at e
  let p := F.wkArrow R
  let q := G.wkArrow R
  exact (compCongr (isoArrow p q e.regular.out.2.1) (isoArrow p q k.1.typed) (.fstEq e)).trans k.2

end

def matchApply {L : Ty sig n m} {u v a : Tm sig n (m+1)} (l : IsType B Γ L)
    (h : Match B (Γ.snoc L) (A.sub TSub.shift) (D.sub TSub.shift)
        (f.sub TSub.shift) (g.sub TSub.shift) u v)
    (X : IsType B Γ A) (t : IsType B Γ E) (z : HasType B (Γ.snoc E) a (L.sub TSub.shift)) :
    Match B (Γ.snoc E) (A.sub TSub.shift) (D.sub TSub.shift)
      (f.sub TSub.shift) (g.sub TSub.shift)
      (u.sub (TSub.snoc TSub.shift a)) (v.sub (TSub.snoc TSub.shift a)) := by
  have k := matchSub (A := A.sub TSub.shift)
    (X.wk l) h ((TypedSubst.shift t.extend).snoc z)
  simp only [Ty.sub_comp,Tm.sub_comp,TSub.shift_snoc] at k
  exact k

/-- RS 10.4. The comparison at the generic variable is the component
of the underlying transformation. Its inverse uses component assembly. -/
def theorem104 (w : WeakFunext B Γ) (C : HasType B Γ c (isSegal (A.arrow D)))
    (U : HasType B Γ d (isSegal D)) (F : HasType B Γ f (A.arrow D))
    (G : HasType B Γ g (A.arrow D)) :
    IsoData B Γ (isos (A.arrow D) c f g) (pointIso A D d f g) := by
  let i := giveIso C U F G
  let j := takeIso C U F G w
  let L := isosForm C F G
  let R := pointIsoForm U F G
  let X := F.regular.out.openPi.1
  refine ⟨_,_,Functions.inverse w i.1.typed j.1.typed ?_ ?_⟩
  · have h := matchApply R j.2 X L i.1.typed.expand
    rw [expand_snoc] at h
    have p := (j.1.typed.wkArrow L).applyArrow i.1.typed.expand
    have q := L.newest
    rw [isos_sub,Ty.arrow_sub] at p q ⊢
    let l := F.wkArrow L
    let r := G.wkArrow L
    exact isoPath (w.wk L) (arrowSegal C L) l r p q
      (compDetect (isoArrow l r p) (isoArrow l r q) (h.trans i.2.sym))
  · have h := matchApply L i.2 X R j.1.typed.expand
    rw [expand_snoc] at h
    have p := (i.1.typed.wkArrow R).applyArrow j.1.typed.expand
    have q := R.newest
    rw [pointIso_sub] at p q ⊢
    let x := X.wk R
    exact Functions.ext (w.wk R) p q (isoPath ((w.wk R).wk x) (weakSegal (weakSegal U R) x)
      (F.wkArrow R).expand (G.wkArrow R).expand p.expand q.expand (h.sym.trans j.2))


end RSTT.RezkComparison.Internal
