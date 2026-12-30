import Foundation.RSTT.Yoneda
import Foundation.RSTT.Simplicial.Segal.Whiskering
import Foundation.RSTT.Simplicial.Segal.Associativity
import Foundation.RSTT.Simplicial.Covariant.DiscreteSegal

/-! RS §10.1 and §10.2 in the deep embedding, with an explicit Segal witness.
The two fibers use separate variables for the left and right inverses. -/
namespace RSTT.RezkComparison.Internal

open RSTT.Simplicial RSTT.Simplicial.Segal Ordinary

variable {decls : List (Arity sig)} {n m l : Nat}
  {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D : Ty sig n m} {σ : TSub sig n m l}
  {x y z c f g h a b u v : Tm sig n m}

set_option maxRecDepth 4096
set_option maxHeartbeats 650000

def left (A : Ty sig n m) (c x y f : Tm sig n m) : Ty sig n m :=
  (hom A y x).fiber (hom A x x) (pre c x y x f) (identity x)

def right (A : Ty sig n m) (c x y f : Tm sig n m) : Ty sig n m :=
  (hom A y x).fiber (hom A y y) (post c y x y f) (identity y)

def bi (A : Ty sig n m) (c x y f : Tm sig n m) : Ty sig n m :=
  .sigma (left A c x y f) ((right A c x y f).sub TSub.shift)

def isos (A : Ty sig n m) (c x y : Tm sig n m) : Ty sig n m :=
  .sigma (hom A x y) (bi (A.sub TSub.shift) (c.sub TSub.shift)
    (x.sub TSub.shift) (y.sub TSub.shift) (.var 0))

def fromObj (A : Ty sig n m) (c x : Tm sig n m) : Ty sig n (m+1) :=
  isos (A.sub TSub.shift) (c.sub TSub.shift) (x.sub TSub.shift) (.var 0)

def based (A : Ty sig n m) (c x : Tm sig n m) : Ty sig n m :=
  .sigma A (fromObj A c x)

/-- Contractibility of each total space. Below this is compared in both
directions with equivalence of the path-induction function (10.5). -/
def complete (A : Ty sig n m) (c : Tm sig n m) : Ty sig n m :=
  .pi A (based (A.sub TSub.shift) (c.sub TSub.shift) (.var 0)).isContr

def rezk (A : Ty sig n m) : Ty sig n m :=
  .sigma (isSegal A) (complete (A.sub TSub.shift) (.var 0))

theorem left_sub (A : Ty sig n m) (c x y f : Tm sig n m) (σ : TSub sig n m l) :
    (left A c x y f).sub σ = left (A.sub σ) (c.sub σ) (x.sub σ) (y.sub σ) (f.sub σ) := by
  rw [left, Ty.fiber_sub, hom_sub, hom_sub, pre_sub, identity_sub]
  rfl

theorem right_sub (A : Ty sig n m) (c x y f : Tm sig n m) (σ : TSub sig n m l) :
    (right A c x y f).sub σ = right (A.sub σ) (c.sub σ) (x.sub σ) (y.sub σ) (f.sub σ) := by
  rw [right, Ty.fiber_sub, hom_sub, hom_sub, post_sub, identity_sub]
  rfl

theorem bi_sub (A : Ty sig n m) (c x y f : Tm sig n m) (σ : TSub sig n m l) :
    (bi A c x y f).sub σ = bi (A.sub σ) (c.sub σ) (x.sub σ) (y.sub σ) (f.sub σ) := by
  rw [bi, Ty.sub, left_sub, Ty.shift_sub, right_sub]
  rfl

theorem isos_sub (A : Ty sig n m) (c x y : Tm sig n m) (σ : TSub sig n m l) :
    (isos A c x y).sub σ = isos (A.sub σ) (c.sub σ) (x.sub σ) (y.sub σ) := by
  simp only [isos, Ty.sub, hom_sub, bi_sub, Ty.shift_sub, Tm.shift_sub]
  rfl

theorem fromObj_sub (A : Ty sig n m) (c x : Tm sig n m) (σ : TSub sig n m l) :
    (fromObj A c x).sub (TSub.lift σ) = fromObj (A.sub σ) (c.sub σ) (x.sub σ) := by
  simp only [fromObj, isos_sub, Ty.shift_sub, Tm.shift_sub]
  rfl

theorem fromObj_inst (A : Ty sig n m) (c x y : Tm sig n m) :
    (fromObj A c x).sub (TSub.one y) = isos A c x y := by
  simp only [fromObj, isos_sub, Ty.drop_inst, Tm.drop_inst]
  rfl

theorem based_sub (A : Ty sig n m) (c x : Tm sig n m) (σ : TSub sig n m l) :
    (based A c x).sub σ = based (A.sub σ) (c.sub σ) (x.sub σ) := by
  rw [based, Ty.sub, fromObj_sub]
  rfl

theorem complete_sub (A : Ty sig n m) (c : Tm sig n m) (σ : TSub sig n m l) :
    (complete A c).sub σ = complete (A.sub σ) (c.sub σ) := by
  rw [complete, Ty.sub, Ty.isContr_sub, based_sub, Ty.shift_sub, Tm.shift_sub]
  rfl

theorem rezk_sub (A : Ty sig n m) (σ : TSub sig n m l) :
    (rezk A).sub σ = rezk (A.sub σ) := by
  rw [rezk, Ty.sub, isSegal_sub, complete_sub, Ty.shift_sub]
  rfl

def biForm (s : HasType B Γ c (isSegal A)) (e : Edge B Γ A x y f) :
    IsType B Γ (bi A c x y f) :=
  let i := idEdge e.src
  let j := idEdge e.tgt
  let a := (Composition.preTyped ⟨e.src,e.tgt,e.src,s⟩ e.arrow).fiber i.arrow
  let b := (Composition.postTyped ⟨e.tgt,e.src,e.tgt,s⟩ e.arrow).fiber j.arrow
  .sigmaF a (b.wk a)

def isosForm (s : HasType B Γ c (isSegal A)) (p : HasType B Γ x A) (q : HasType B Γ y A) :
    IsType B Γ (isos A c x y) := by
  let t := homForm p q
  refine .sigmaF t (biForm (by rw [← isSegal_sub]; exact s.wk t) ?_)
  exact ⟨p.wk t,q.wk t,by rw [← hom_sub]; exact t.newest⟩

def fromForm (s : HasType B Γ c (isSegal A)) (p : HasType B Γ x A) :
    IsType B (Γ.snoc A) (fromObj A c x) :=
  let a := p.regular.out
  isosForm (by rw [← isSegal_sub]; exact s.wk a) (p.wk a) a.newest

def completeForm (t : IsType B Γ A) (s : HasType B Γ c (isSegal A)) :
    IsType B Γ (complete A c) :=
  .piF t (Derivation.sigmaF (t.wk t)
    (fromForm (by rw [← isSegal_sub]; exact s.wk t) t.newest)).isContr

def rezkForm (t : IsType B Γ A) : IsType B Γ (rezk A) :=
  let a := segalForm t
  .sigmaF a (completeForm (t.wk a) (by rw [← isSegal_sub]; exact a.newest))

def introBi (s : HasType B Γ c (isSegal A)) (e : Edge B Γ A x y f)
    (k : HasType B Γ a (left A c x y f)) (j : HasType B Γ b (right A c x y f)) :
    HasType B Γ (.pair a b) (bi A c x y f) :=
  .pair k.regular.out (biForm s e).openSigma.2 k (by rw [Ty.drop_inst]; exact j)

def introIso (s : HasType B Γ c (isSegal A)) (e : Edge B Γ A x y f)
    (k : HasType B Γ a (bi A c x y f)) : HasType B Γ (.pair f a) (isos A c x y) :=
  .pair e.arrow.regular.out (isosForm s e.src e.tgt).openSigma.2 e.arrow
    (by rw [bi_sub,Ty.drop_inst,Tm.drop_inst,Tm.drop_inst,Tm.drop_inst]; exact k)

def identityIso (s : HasType B Γ c (isSegal A)) (p : HasType B Γ x A) :
    Witness B Γ (isos A c x x) := by
  let i := idEdge p
  let v := composition s i i
  have k : Path B Γ (hom A x x) (comp c x x x (identity x) (identity x)) (identity x) :=
    leftUnit s.witness i
  let e := Derivation.refl i.arrow
  let u := (v.preTyped i.arrow).fiberPair i.arrow (k.changeEnds (v.preBeta i.arrow i.arrow).sym e).typed
  let z := (v.postTyped i.arrow).fiberPair i.arrow (k.changeEnds (v.postBeta i.arrow i.arrow).sym e).typed
  exact (introIso s i (introBi s i u z)).witness

def idtoiso (A : Ty sig n m) (c x y a : Tm sig n m) : Tm sig n m :=
  .pathMap A x (fromObj A c x) a y

def idtoisoTyped (s : HasType B Γ c (isSegal A)) (p : HasType B Γ x A)
    (q : HasType B Γ y A) (k : HasType B Γ a (isos A c x x)) :
    HasType B Γ (idtoiso A c x y a) ((Ty.path A x y).arrow (isos A c x y)) := by
  rw [← fromObj_inst]
  exact (fromForm s p).pathMap p (by rw [fromObj_inst]; exact k) q

def idtoisoBeta (s : HasType B Γ c (isSegal A)) (p : HasType B Γ x A)
    (k : HasType B Γ a (isos A c x x)) :
    TmEq B Γ (.app (idtoiso A c x x a) (.refl x)) a (isos A c x x) := by
  rw [← fromObj_inst]
  exact (fromForm s p).transportBeta p (by rw [fromObj_inst]; exact k)

def applyComplete (r : Witness B Γ (complete A c)) (p : HasType B Γ x A) :
    Contr B Γ (based A c x) := by
  have h := Derivation.app r.typed p
  rw [Ty.isContr_sub,based_sub,Ty.drop_inst,Tm.drop_inst] at h
  exact h.witness

def idtoisoEquiv (r : Witness B Γ (complete A c)) (p : HasType B Γ x A)
    (q : HasType B Γ y A) (k : HasType B Γ a (isos A c x x)) :
    Witness B Γ ((Ty.path A x y).isEquiv (isos A c x y) (idtoiso A c x y a)) := by
  rw [← fromObj_inst]
  exact Total.pathMapEquiv (applyComplete r p) p (by rw [fromObj_inst]; exact k) q

def basedOfIdtoiso (s : HasType B Γ c (isSegal A)) (p : HasType B Γ x A)
    (k : HasType B Γ a (isos A c x x))
    (e : ∀ {l} {Δ : Ctx sig n l} {σ : TSub sig n m l} {b : Tm sig n l},
      TypedSubst B Γ Δ σ → HasType B Δ b (A.sub σ) →
      Witness B Δ ((Ty.path (A.sub σ) (x.sub σ) b).isEquiv
        (isos (A.sub σ) (c.sub σ) (x.sub σ) b)
        (idtoiso (A.sub σ) (c.sub σ) (x.sub σ) b (a.sub σ)))) :
    Contr B Γ (based A c x) := by
  refine Total.basedContr (fromForm s p) p (u := a) (by rw [fromObj_inst]; exact k) ?_
  intro l Δ σ b h t
  rw [fromObj_sub,fromObj_inst]
  exact e h t

end RSTT.RezkComparison.Internal
