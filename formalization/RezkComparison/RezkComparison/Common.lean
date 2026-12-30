import RezkComparison.Internal

/-! RS 10.1. Extract one common inverse by whiskering the two unit
paths. This construction does not assume any function extensionality. -/
namespace RSTT.RezkComparison.Internal

open RSTT.Simplicial RSTT.Simplicial.Segal Ordinary

variable {decls : List (Arity sig)} {n m l : Nat}
  {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D : Ty sig n m} {σ : TSub sig n m l}
  {x y z c f g h a b u v : Tm sig n m}

set_option maxRecDepth 4096
set_option maxHeartbeats 650000

structure Common (B : Base (Language.mk theory decls) n) (Γ : Ctx sig n m)
    (A : Ty sig n m) (c x y f g : Tm sig n m) where
  segal : HasType B Γ c (isSegal A)
  forward : Edge B Γ A x y f
  backward : Edge B Γ A y x g
  gf : Path B Γ (hom A x x) (comp c x y x f g) (identity x)
  fg : Path B Γ (hom A y y) (comp c y x y g f) (identity y)

def agree (s : HasType B Γ c (isSegal A)) (e : Edge B Γ A x y f)
    (k : Edge B Γ A y x g) (i : Edge B Γ A y x h)
    (p : Path B Γ (hom A x x) (comp c x y x f g) (identity x))
    (q : Path B Γ (hom A y y) (comp c y x y h f) (identity y)) :
    Path B Γ (hom A y x) g h := by
  let a := (composition s i (idEdge e.src)).preAp i.arrow p.typed
  let b := (composition s (idEdge e.tgt) k).postAp q.typed k.arrow
  exact (rightUnit s.witness k).reverse.concat
    (b.witness.reverse.concat ((associativity s i e k).reverse.concat
      (a.witness.concat (leftUnit s.witness i))))

def common (s : HasType B Γ c (isSegal A)) (e : Edge B Γ A x y f)
    (t : HasType B Γ a (bi A c x y f)) : Common B Γ A c x y f a.fst.fst := by
  have z := Derivation.snd t
  rw [Ty.drop_inst] at z
  let k : Edge B Γ A y x a.fst.fst := ⟨e.tgt,e.src,.fst (.fst t)⟩
  let i : Edge B Γ A y x a.snd.fst := ⟨e.tgt,e.src,.fst z⟩
  have l := Derivation.snd (Derivation.fst t)
  have r := Derivation.snd z
  rw [Ty.fiberField_inst] at l r
  let p := l.witness.changeEnds ((composition s e k).preBeta e.arrow k.arrow)
    (.refl (idEdge e.src).arrow)
  let q := r.witness.changeEnds ((composition s i e).postBeta i.arrow e.arrow)
    (.refl (idEdge e.tgt).arrow)
  let d := (composition s k e).postAp (agree s e k i p q).typed e.arrow
  exact ⟨s,e,k,p,d.witness.concat q⟩

namespace Common

variable (r : Common B Γ A c x y f g)
include r

def flip : Common B Γ A c y x g f := ⟨r.segal,r.backward,r.forward,r.fg,r.gf⟩

def wk (t : IsType B Γ D) :
    Common B (Γ.snoc D) (A.sub TSub.shift) (c.sub TSub.shift) (x.sub TSub.shift)
      (y.sub TSub.shift) (f.sub TSub.shift) (g.sub TSub.shift) := by
  refine ⟨by rw [← isSegal_sub]; exact r.segal.wk t,r.forward.wk t,r.backward.wk t,?_,?_⟩
  · have e := r.gf.wk t
    rw [Ty.sub,hom_sub,comp_sub,identity_sub] at e
    exact e
  · have e := r.fg.wk t
    rw [Ty.sub,hom_sub,comp_sub,identity_sub] at e
    exact e

def witness : Witness B Γ (bi A c x y f) := by
  let i := r.forward
  let j := r.backward
  let p := composition r.segal i j
  let q := composition r.segal j i
  let k := r.gf.changeEnds (p.preBeta i.arrow j.arrow).sym (.refl (idEdge i.src).arrow)
  let l := r.fg.changeEnds (q.postBeta j.arrow i.arrow).sym (.refl (idEdge i.tgt).arrow)
  let u := (p.preTyped i.arrow).fiberPair j.arrow k.typed
  let v := (q.postTyped i.arrow).fiberPair j.arrow l.typed
  exact (introBi r.segal i u v).witness

end Common

end RSTT.RezkComparison.Internal
