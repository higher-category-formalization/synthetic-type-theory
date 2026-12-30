import RezkTransfer.Product

/-! Replace equations on composites by triangles before interpreting a finite weight. -/
namespace RSTT.RezkComparison.Fillers
open RSTT.Simplicial RSTT.Simplicial.Segal RSTT.Ordinary Internal
variable {n m l : Nat} {decls : List (Arity sig)} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l} {A D E : Ty sig n m} {x y z f g h a b c : Tm sig n m} {P Q : Ty sig n (m+1)} {σ : TSub sig n m l}
set_option maxRecDepth 4096
set_option maxHeartbeats 600000


def Both.convertLeft (w : Both B Γ D E) (e : TyEq B Γ A D) : Both B Γ A E := by
  let t := e.regular.out.1
  let k := CtxEq.snoc (.refl e.regular.ctx) t w.to.src e
  refine ⟨⟨t,w.to.tgt,⟨_,w.to.i.typed.changeCtx k.fit⟩,
    ⟨_,.conv w.to.r.typed ((Derivation.tySym e).wk w.to.tgt)⟩,?_⟩,
    ⟨w.back.src,t,⟨_,.conv w.back.i.typed ((Derivation.tySym e).wk w.back.src)⟩,
    ⟨_,w.back.r.typed.changeCtx k.fit⟩,w.back.law⟩⟩
  let j := w.to.law.typed.changeCtx k.fit
  exact j.witness.convert (.pathEq ((Derivation.tySym e).wk t)
    (.refl j.regular.out.openPath.2.1) (.refl j.regular.out.openPath.2.2))

def compareCell (s : HasType B Γ c (isSegal A)) (u : Edge B Γ A x y f)
    (v : Edge B Γ A y z g) (r : Edge B Γ A x z h)
    (e : TmEq B Γ a (comp c x y z f g) (hom A x z)) :
    Both B Γ (.path (hom A x z) a h) (hom₂ A f g h) := by
  let h₁ := triangleMapTyped u v (composeEdge s u v) (composeCell s u v) r
  have h₂ := (triangleFamily u v).instantiate r.arrow.regular.ctx r.arrow
  rw [triangles_inst] at h₂
  exact (both h₁ h₂ (theorem512 s u v r)).convertLeft
    (.pathEq (.tyRefl r.arrow.regular.out) e (.refl r.arrow))

def ldata (A : Ty sig n m) (x y f : Tm sig n m) :=
  Ty.sigma (hom A y x) (hom₂ (A.sub TSub.shift) (f.sub TSub.shift) (.var 0) (identity (x.sub TSub.shift)))

def rdata (A : Ty sig n m) (x y f : Tm sig n m) :=
  Ty.sigma (hom A y x) (hom₂ (A.sub TSub.shift) (.var 0) (f.sub TSub.shift) (identity (y.sub TSub.shift)))

def Both.total (t : IsType B Γ A) (w : Both B (Γ.snoc A) P Q) :
    Both B Γ (.sigma A P) (.sigma A Q) := ⟨w.to.sigma t,w.back.sigma t⟩

def cmpL (s : HasType B Γ c (isSegal A)) (e : Edge B Γ A x y f) :
    Both B Γ (left A c x y f) (ldata A x y f) := by
  let t := homForm e.tgt e.src
  let u := e.wk t
  have v : Edge B (Γ.snoc (hom A y x)) (A.sub TSub.shift) (y.sub TSub.shift) (x.sub TSub.shift) (.var 0) :=
    ⟨u.tgt,u.src,by rw [← hom_sub]; exact t.newest⟩
  have d := s.wk t
  rw [Judgment.sub, isSegal_sub] at d
  refine Both.total t ?_
  rw [Ty.fiberField, Tm.expand, pre_sub, hom_sub, identity_sub]
  exact compareCell d u v (idEdge u.src)
    (Composition.preBeta ⟨u.src,u.tgt,u.src,d⟩ u.arrow v.arrow)

def cmpR (s : HasType B Γ c (isSegal A)) (e : Edge B Γ A x y f) :
    Both B Γ (right A c x y f) (rdata A x y f) := by
  let t := homForm e.tgt e.src
  let u := e.wk t
  have v : Edge B (Γ.snoc (hom A y x)) (A.sub TSub.shift) (y.sub TSub.shift) (x.sub TSub.shift) (.var 0) :=
    ⟨u.tgt,u.src,by rw [← hom_sub]; exact t.newest⟩
  have d := s.wk t
  rw [Judgment.sub, isSegal_sub] at d
  refine Both.total t ?_
  rw [Ty.fiberField, Tm.expand, post_sub, hom_sub, identity_sub]
  exact compareCell d v u (idEdge u.tgt)
    (Composition.postBeta ⟨u.tgt,u.src,u.tgt,d⟩ v.arrow u.arrow)

def data (A : Ty sig n m) (x y f : Tm sig n m) :=
  product (ldata A x y f) (rdata A x y f)

def arrows (A : Ty sig n m) (x y : Tm sig n m) :=
  Ty.sigma (hom A x y) (data (A.sub TSub.shift) (x.sub TSub.shift) (y.sub TSub.shift) (.var 0))

def source (A : Ty sig n m) (x : Tm sig n m) :=
  Ty.sigma A (arrows (A.sub TSub.shift) (x.sub TSub.shift) (.var 0))

def criterion (A : Ty sig n m) :=
  Ty.pi A (source (A.sub TSub.shift) (.var 0)).isContr

def compareBi (s : HasType B Γ c (isSegal A)) (e : Edge B Γ A x y f) :
    Both B Γ (bi A c x y f) (data A x y f) :=
  let l := cmpL s e
  let r := cmpR s e
  ⟨l.to.prod r.to, l.back.prod r.back⟩

def compareIso (s : HasType B Γ c (isSegal A)) (p : HasType B Γ x A) (q : HasType B Γ y A) :
    Both B Γ (isos A c x y) (arrows A x y) := by
  let t := homForm p q
  refine Both.total t (compareBi (by rw [← isSegal_sub]; exact s.wk t) ?_)
  exact ⟨p.wk t,q.wk t,by rw [← hom_sub]; exact t.newest⟩

def compareBased (s : HasType B Γ c (isSegal A)) (p : HasType B Γ x A) :
    Both B Γ (based A c x) (source A x) := by
  let t := p.regular.out
  exact Both.total t (compareIso (by rw [← isSegal_sub]; exact s.wk t) (p.wk t) t.newest)

def toCriterion (t : IsType B Γ A) (s : HasType B Γ c (isSegal A))
    (u : Witness B Γ (complete A c)) : Witness B Γ (criterion A) :=
  ((compareBased (by rw [← isSegal_sub]; exact s.wk t) t.newest).back.contract u.typed.expand.witness).lam

def ofCriterion (t : IsType B Γ A) (s : HasType B Γ c (isSegal A))
    (u : Witness B Γ (criterion A)) : Witness B Γ (complete A c) :=
  ((compareBased (by rw [← isSegal_sub]; exact s.wk t) t.newest).to.contract u.typed.expand.witness).lam

end RSTT.RezkComparison.Fillers
