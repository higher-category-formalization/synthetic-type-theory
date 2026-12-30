import RezkComparison.Invertible
import RezkComparison.Triple
import Foundation.RSTT.Ordinary.Derived.Identity.ContractibleElim

/-! Internal version of RS 10.10. The direction from all arrows
invertible in a Rezk type to discreteness uses a strict retract.
In the other direction, extension over a contractible space supplies
inverse data generically and 10.2 contracts the space of choices. -/
namespace RSTT.RezkComparison.Internal

open RSTT.Simplicial RSTT.Simplicial.Segal Ordinary

variable {decls : List (Arity sig)} {n m l : Nat}
  {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D : Ty sig n m} {σ : TSub sig n m l}
  {x y z c f g h a b u v : Tm sig n m}

set_option maxRecDepth 4096
set_option maxHeartbeats 650000

def atEdge (A : Ty sig n m) (c x : Tm sig n m) : Ty sig n (m+2) :=
  bi ((A.sub TSub.shift).sub TSub.shift) ((c.sub TSub.shift).sub TSub.shift)
    ((x.sub TSub.shift).sub TSub.shift) (.var 1) (.var 0)

def everyFrom (A : Ty sig n m) (c x : Tm sig n m) :=
  Ty.pi A (.pi (outgoing A x) (atEdge A c x))

def every (A : Ty sig n m) (c : Tm sig n m) :=
  Ty.pi A (everyFrom (A.sub TSub.shift) (c.sub TSub.shift) (.var 0))

def groupoidal (A : Ty sig n m) :=
  Ty.sigma (isSegal A) (.sigma (complete (A.sub TSub.shift) (.var 0))
    ((every (A.sub TSub.shift) (.var 0)).sub TSub.shift))

theorem edge_inst (A : Ty sig n m) (c x y f : Tm sig n m) :
    (atEdge A c x).sub (TSub.two y f) = bi A c x y f := by
  have eq : TSub.comp TSub.shift (TSub.one y) = Tm.var := rfl
  simp only [atEdge,bi_sub,TSub.two,Ty.sub_comp,Tm.sub_comp,TSub.assoc,TSub.shift_snoc,eq,Ty.sub_id,Tm.sub_id]
  rfl

theorem every_sub (A : Ty sig n m) (c : Tm sig n m) (σ : TSub sig n m l) :
    (every A c).sub σ = every (A.sub σ) (c.sub σ) := by
  simp only [every, everyFrom, Ty.sub, outgoing_sub, atEdge, bi_sub, Ty.shift_sub, Tm.shift_sub]
  rfl

def fieldForm (s : HasType B Γ c (isSegal A)) (p : HasType B Γ x A) :
    IsType B ((Γ.snoc A).snoc (outgoing A x)) (atEdge A c x) :=
  (fromForm s p).openSigma.2

def everyForm (t : IsType B Γ A) (s : HasType B Γ c (isSegal A)) :
    IsType B Γ (every A c) :=
  .piF t (.piF (t.wk t) (.piF (outForm t.newest)
    (fieldForm (by rw [← isSegal_sub]; exact s.wk t) t.newest)))

def identityBi (s : HasType B Γ c (isSegal A)) (p : HasType B Γ x A) :
    Witness B Γ (bi A c x x (identity x)) :=
  let i := idEdge p
  let r : Common B Γ A c x x (identity x) (identity x) :=
    ⟨s,i,i,leftUnit s.witness i,rightUnit s.witness i⟩
  r.witness

def generic (s : HasType B Γ c (isSegal A)) (d : Witness B Γ (isDiscrete A))
    (p : HasType B Γ x A) :
    Witness B ((Γ.snoc A).snoc (outgoing A x)) (atEdge A c x) := by
  let z := identityBi s p
  exact (Contractible.extendPair (outContr d p) (fieldForm s p) p
    (b := identity x) (by rw [outgoing_inst]; exact (idEdge p).arrow)
    (d := z.term) (by rw [edge_inst]; exact z.typed)).1

def all (s : HasType B Γ c (isSegal A)) (d : Witness B Γ (isDiscrete A)) :
    Witness B Γ (every A c) := by
  let t := d.typed.regular.out.openPi.1
  have k := d.wk t
  have q := s.wk t
  rw [isDiscrete_sub] at k
  rw [Judgment.sub,isSegal_sub] at q
  exact (generic q k t.newest).lam.lam.lam

def basedContr (w : WeakFunext B Γ) (s : HasType B Γ c (isSegal A))
    (d : Witness B Γ (isDiscrete A)) (p : HasType B Γ x A) : Contr B Γ (based A c x) := by
  let a := p.regular.out
  let t := outForm p
  have e := t.newest
  have q := (s.wk a).wk t
  rw [outgoing,hom_sub] at e
  simp only [Judgment.sub,isSegal_sub] at q
  let i := Edge.mk ((p.wk a).wk t) (a.newest.wk t) e
  let k := theorem102 ((w.wk a).wk t) q i (generic s d p).typed
  exact Triples.contract (outContr d p) k

def completeOfDiscrete (w : WeakFunext B Γ) (s : HasType B Γ c (isSegal A))
    (d : Witness B Γ (isDiscrete A)) : Witness B Γ (complete A c) := by
  let t := d.typed.regular.out.openPi.1
  have k := d.wk t
  have q := s.wk t
  rw [isDiscrete_sub] at k
  rw [Judgment.sub,isSegal_sub] at q
  exact (basedContr (w.wk t) q k t.newest).lam

def discrete (e : Witness B Γ (complete A c)) (u : Witness B Γ (every A c)) :
    Witness B Γ (isDiscrete A) := by
  let t := e.typed.regular.out.openPi.1
  have v := Triples.retract u.typed.expand.expand.expand e.typed.expand.witness
  apply discreteOfLocal
  apply Witness.lam
  apply (constantLine t.newest).contractStart
  rw [constantTotal]
  exact v

def forward (w : WeakFunext B Γ) (ax : Relative.Funext B Γ hi line)
    (d : Witness B Γ (isDiscrete A)) : Witness B Γ (groupoidal A) := by
  let t := d.typed.regular.out.openPi.1
  let s := discreteSegal d ax
  let e := completeOfDiscrete w s.typed d
  let u := all s.typed d
  let k := segalForm t
  have z := k.newest
  rw [isSegal_sub] at z
  let a := completeForm (t.wk k) z
  let b := everyForm (t.wk k) z
  refine Witness.pair (Derivation.sigmaF a (b.wk a)) s.typed ?_
  rw [Ty.sub, complete_sub, Ty.drop_inst, Ty.shift_sub, every_sub, Ty.drop_inst]
  exact Witness.pair ((everyForm t s.typed).wk e.typed.regular.out) e.typed
    (by rw [Ty.drop_inst]; exact u)

def backward (r : Witness B Γ (groupoidal A)) : Witness B Γ (isDiscrete A) := by
  have u := Derivation.snd r.typed
  rw [Ty.sub, complete_sub, Ty.drop_inst, Ty.shift_sub, every_sub, Ty.drop_inst] at u
  have e := Derivation.fst u
  have t := Derivation.snd u
  rw [Ty.drop_inst] at t
  exact discrete e.witness t.witness

end RSTT.RezkComparison.Internal
