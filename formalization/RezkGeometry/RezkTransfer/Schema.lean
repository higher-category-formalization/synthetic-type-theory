import RezkTransfer.Triangles

/-! The two inverse diagrams over objects and arrows. -/
namespace RSTT.RezkComparison.Fillers
open RSTT.Simplicial RSTT.Simplicial.Segal RSTT.Ordinary Internal
variable {n m l : Nat} {decls : List (Arity sig)} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l} {A D E : Ty sig n m} {x y z f g h a b c : Tm sig n m} {P Q : Ty sig n (m+1)} {σ : TSub sig n m l}
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

def allData (A : Ty sig n m) :=
  Ty.pi A (.pi (A.sub TSub.shift) (.pi (outgoing (A.sub TSub.shift) (.var 0))
    (data (((A.sub TSub.shift).sub TSub.shift).sub TSub.shift) (.var 2) (.var 1) (.var 0))))

theorem data_sub (A : Ty sig n m) (x y f : Tm sig n m) (σ : TSub sig n m l) :
    (data A x y f).sub σ = data (A.sub σ) (x.sub σ) (y.sub σ) (f.sub σ) := by
  simp only [data, product_sub, ldata, rdata, Ty.sub, hom_sub, hom₂_sub, Ty.shift_sub,
    Tm.shift_sub, identity_sub]
  rfl

theorem criterion_sub (A : Ty sig n m) (σ : TSub sig n m l) :
    (criterion A).sub σ = criterion (A.sub σ) := by
  simp only [criterion, source, arrows, Ty.sub, hom_sub, data_sub, Ty.shift_sub, Tm.shift_sub,
    Ty.isContr_sub]
  rfl

theorem allData_sub (A : Ty sig n m) (σ : TSub sig n m l) :
    (allData A).sub σ = allData (A.sub σ) := by
  simp only [allData, Ty.sub, outgoing_sub, data_sub, Ty.shift_sub]
  rfl

theorem groupoidal_sub (A : Ty sig n m) (σ : TSub sig n m l) :
    (groupoidal A).sub σ = groupoidal (A.sub σ) := by
  simp only [groupoidal, Ty.sub, isSegal_sub, complete_sub, every_sub, Ty.shift_sub]
  rfl

def reverseEdge (e : Edge B Γ A x y f) :
    Edge B (Γ.snoc (hom A y x)) (A.sub TSub.shift) (y.sub TSub.shift) (x.sub TSub.shift) (.var 0) :=
  let t := homForm e.tgt e.src
  ⟨e.tgt.wk t,e.src.wk t,by rw [← hom_sub]; exact t.newest⟩

def wall (u : Edge B Γ A x y f) (v : Edge B Γ A y z g) (r : Edge B Γ A x z h) :
    IsType B Γ (hom₂ A f g h) := by
  rw [← triangles_inst]
  exact (triangleFamily u v).instantiate r.arrow.regular.ctx r.arrow

def dataForm (e : Edge B Γ A x y f) : IsType B Γ (data A x y f) :=
  let t := homForm e.tgt e.src
  let w := e.wk t
  let v := reverseEdge e
  mk (.sigmaF t (wall w v (idEdge w.src))) (.sigmaF t (wall v w (idEdge w.tgt)))

def arrowForm (p : HasType B Γ x A) (q : HasType B Γ y A) : IsType B Γ (arrows A x y) :=
  let t := homForm p q
  .sigmaF t (dataForm ⟨p.wk t,q.wk t,by rw [← hom_sub]; exact t.newest⟩)

def criterionForm (t : IsType B Γ A) : IsType B Γ (criterion A) :=
  let v := t.wk t
  .piF t (Derivation.sigmaF v (arrowForm (t.newest.wk v) v.newest)).isContr

def allForm (t : IsType B Γ A) : IsType B Γ (allData A) :=
  let v := t.wk t
  .piF t (.piF v (.piF (outForm t.newest) (arrowForm (t.newest.wk v) v.newest).openSigma.2))

def groupForm (t : IsType B Γ A) : IsType B Γ (groupoidal A) := by
  let k := segalForm t
  have z := k.newest
  rw [isSegal_sub] at z
  let a := completeForm (t.wk k) z
  exact .sigmaF k (.sigmaF a ((everyForm (t.wk k) z).wk a))

def R.run (w : R B Γ A D) (u : Witness B Γ A) : Witness B Γ D := by
  have k := w.i.inst u.typed
  rw [Ty.drop_inst] at k
  exact k

def compareAll (t : IsType B Γ A) (s : HasType B Γ c (isSegal A)) :
    Both B (((Γ.snoc A).snoc (A.sub TSub.shift)).snoc (outgoing (A.sub TSub.shift) (.var 0)))
      (atEdge (A.sub TSub.shift) (c.sub TSub.shift) (.var 0))
      (data (((A.sub TSub.shift).sub TSub.shift).sub TSub.shift) (.var 2) (.var 1) (.var 0)) := by
  let v := t.wk t
  let p := outForm t.newest
  have b := ((s.wk t).wk v).wk p
  simp only [Judgment.sub, isSegal_sub] at b
  have k := p.newest
  rw [outgoing,hom_sub] at k
  exact compareBi b ⟨(t.newest.wk v).wk p,v.newest.wk p,k⟩

def forgetRezk (u : Witness B Γ (rezk A)) : Witness B Γ (criterion A) := by
  have k := Derivation.snd u.typed
  rw [complete_sub, Ty.drop_inst] at k
  exact toCriterion k.regular.out.openPi.1 (.fst u.typed) k.witness

def makeRezk (t : IsType B Γ A) (s : Witness B Γ (isSegal A)) (u : Witness B Γ (criterion A)) :
    Witness B Γ (rezk A) := by
  refine Witness.pair (rezkForm t).openSigma.2 s.typed ?_
  rw [complete_sub,Ty.drop_inst]
  exact ofCriterion t s.typed u

def forgetAll (t : IsType B Γ A) (u : Witness B Γ (groupoidal A)) :
    Witness B Γ (allData A) := by
  have q := Derivation.snd u.typed
  rw [Ty.sub, complete_sub, Ty.drop_inst, Ty.shift_sub, every_sub, Ty.drop_inst] at q
  have r := Derivation.snd q
  rw [Ty.drop_inst] at r
  exact ((compareAll t (.fst u.typed)).to.run r.expand.expand.expand.witness).lam.lam.lam

def forgetEvery (t : IsType B Γ A) (u : Witness B Γ (groupoidal A)) :
    Witness B Γ (rezk A) := by
  have q := Derivation.snd u.typed
  rw [Ty.sub, complete_sub, Ty.drop_inst, Ty.shift_sub, every_sub, Ty.drop_inst] at q
  refine Witness.pair (rezkForm t).openSigma.2 (.fst u.typed) ?_
  rw [complete_sub,Ty.drop_inst]
  exact (Derivation.fst q).witness

def pairGroup (t : IsType B Γ A) (s : HasType B Γ c (isSegal A)) (e : Witness B Γ (complete A c))
    (u : Witness B Γ (every A c)) : Witness B Γ (groupoidal A) := by
  refine Witness.pair (groupForm t).openSigma.2 s ?_
  rw [Ty.sub,complete_sub,Ty.drop_inst,Ty.shift_sub,every_sub,Ty.drop_inst]
  exact Witness.pair ((everyForm t s).wk e.typed.regular.out) e.typed (by rw [Ty.drop_inst]; exact u)

def makeGroup (t : IsType B Γ A) (s : Witness B Γ (rezk A)) (d : Witness B Γ (allData A)) :
    Witness B Γ (groupoidal A) := by
  have k := Derivation.snd s.typed
  rw [complete_sub, Ty.drop_inst] at k
  exact pairGroup t (.fst s.typed) k.witness
    ((compareAll t (.fst s.typed)).back.run d.typed.expand.expand.expand.witness).lam.lam.lam

/-- The arrow of the image of reflexivity computes to the constant line. -/
def sendsRefl (s : HasType B Γ c (isSegal A)) (p : HasType B Γ x A) :
    TmEq B Γ (.fst (.app (idtoiso A c x x (identityIso s p).term) (.refl x)))
      (identity x) (hom A x x) := by
  let i := idEdge p
  let v := composition s i i
  let k := leftUnit s.witness i
  let e := Derivation.refl i.arrow
  let u := (v.preTyped i.arrow).fiberPair i.arrow
    (k.changeEnds (v.preBeta i.arrow i.arrow).sym e).typed
  let z := (v.postTyped i.arrow).fiberPair i.arrow
    (k.changeEnds (v.postBeta i.arrow i.arrow).sym e).typed
  let b := introBi s i u z
  refine (Derivation.fstEq (idtoisoBeta s p (identityIso s p).typed)).trans
    (.fstBeta i.arrow.regular.out (isosForm s p p).openSigma.2 i.arrow (b := _) ?_)
  rw [bi_sub,Ty.drop_inst,Tm.drop_inst,Tm.drop_inst]
  exact b

end RSTT.RezkComparison.Fillers
