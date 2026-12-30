import RezkComparison.Common
import Foundation.RSTT.Simplicial.Covariant.DependentTotal

/-! RS 10.2. Composition on either side is an equivalence in the
presence of an inverse. The local weak function extensionality scheme
supplies paths of functions. -/
namespace RSTT.RezkComparison.Internal

open RSTT.Simplicial RSTT.Simplicial.Segal Ordinary

variable {decls : List (Arity sig)} {n m l : Nat}
  {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D : Ty sig n m} {σ : TSub sig n m l}
  {x y z c f g h a b u v : Tm sig n m}

set_option maxRecDepth 4096
set_option maxHeartbeats 650000

namespace Common
variable (r : Common B Γ A c x y f g)
include r

def preCancel (k : Edge B Γ A y z h) :
    Path B Γ (hom A y z) (.app (pre c y x z g) (.app (pre c x y z f) h)) h := by
  let d := composition r.segal r.forward k
  let e : Composition B Γ A y x z c := ⟨k.src,r.forward.src,k.tgt,r.segal⟩
  let p := composition r.segal (idEdge k.src) k
  let a := associativity r.segal r.backward r.forward k
  let b := (p.postAp r.fg.typed k.arrow).witness
  let eq := ((e.preTyped r.backward.arrow).arrowCongr
    (d.preBeta r.forward.arrow k.arrow)).trans
      (e.preBeta r.backward.arrow (d.apply r.forward.arrow k.arrow))
  exact eq.toPath.concat (a.concat (b.concat (rightUnit r.segal.witness k)))

def postCancel (k : Edge B Γ A z x h) :
    Path B Γ (hom A z x) (.app (post c z y x g) (.app (post c z x y f) h)) h := by
  let d := composition r.segal k r.forward
  let e : Composition B Γ A z y x c := ⟨k.src,r.forward.tgt,k.tgt,r.segal⟩
  let p := composition r.segal k (idEdge k.tgt)
  let a := associativity r.segal k r.forward r.backward
  let b := (p.preAp k.arrow r.gf.typed).witness
  let eq := ((e.postTyped r.backward.arrow).arrowCongr
    (d.postBeta k.arrow r.forward.arrow)).trans
      (e.postBeta (d.apply k.arrow r.forward.arrow) r.backward.arrow)
  exact eq.toPath.concat (a.reverse.concat (b.concat (leftUnit r.segal.witness k)))

def preGeneric (k : HasType B Γ z A) :
    Path B (Γ.snoc (hom A y z)) ((hom A y z).sub TSub.shift)
      (.app ((pre c y x z g).sub TSub.shift) (pre c x y z f).expand) (.var 0) := by
  let t := homForm r.forward.tgt k
  have p := t.newest
  rw [hom_sub] at p
  rw [hom_sub,Tm.expand,pre_sub,pre_sub]
  exact (r.wk t).preCancel ⟨r.forward.tgt.wk t,k.wk t,p⟩

def postGeneric (k : HasType B Γ z A) :
    Path B (Γ.snoc (hom A z x)) ((hom A z x).sub TSub.shift)
      (.app ((post c z y x g).sub TSub.shift) (post c z x y f).expand) (.var 0) := by
  let t := homForm k r.forward.src
  have p := t.newest
  rw [hom_sub] at p
  rw [hom_sub,Tm.expand,post_sub,post_sub]
  exact (r.wk t).postCancel ⟨k.wk t,r.forward.src.wk t,p⟩

def preInverse (w : WeakFunext B Γ) (k : HasType B Γ z A) :
    Inverse B Γ (hom A y z) (hom A x z) (pre c x y z f) (pre c y x z g) :=
  Functions.inverse w
    (Composition.preTyped ⟨r.forward.src,r.forward.tgt,k,r.segal⟩ r.forward.arrow)
    (Composition.preTyped ⟨r.backward.src,r.backward.tgt,k,r.segal⟩ r.backward.arrow)
    (r.preGeneric k) (r.flip.preGeneric k)

def postInverse (w : WeakFunext B Γ) (k : HasType B Γ z A) :
    Inverse B Γ (hom A z x) (hom A z y) (post c z x y f) (post c z y x g) :=
  Functions.inverse w
    (Composition.postTyped ⟨k,r.forward.src,r.forward.tgt,r.segal⟩ r.forward.arrow)
    (Composition.postTyped ⟨k,r.backward.src,r.backward.tgt,r.segal⟩ r.backward.arrow)
    (r.postGeneric k) (r.flip.postGeneric k)

def contract (w : WeakFunext B Γ) : Contr B Γ (bi A c x y f) :=
  let p := r.forward.src
  let q := r.forward.tgt
  let l := (r.preInverse w p).fiber (idEdge p).arrow
  let j := (r.postInverse w q).fiber (idEdge q).arrow
  DependentTriangle.sigmaContr l (j.weakenContr l.center.regular.out)

end Common

def theorem102 (w : WeakFunext B Γ) (s : HasType B Γ c (isSegal A))
    (e : Edge B Γ A x y f) (t : HasType B Γ a (bi A c x y f)) :
    Contr B Γ (bi A c x y f) := (common s e t).contract w

end RSTT.RezkComparison.Internal
