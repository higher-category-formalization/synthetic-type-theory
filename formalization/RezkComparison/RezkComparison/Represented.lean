import RezkComparison.Common

/-! RS 10.11. The image of the identity under a fiberwise equivalence
of outgoing families has inverse data. Only the components at the two
representing objects have to be equivalences. -/
namespace RSTT.RezkComparison.Internal

open RSTT.Simplicial RSTT.Simplicial.Segal Ordinary

variable {decls : List (Arity sig)} {n m l : Nat}
  {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D : Ty sig n m} {P : Ty sig n (m+1)} {σ : TSub sig n m l}
  {x y z c d f g h a b u v i j k e : Tm sig n m}

set_option maxRecDepth 4096
set_option maxHeartbeats 750000


namespace Represented

def componentEquiv (A : Ty sig n m) (a b f x : Tm sig n m) :=
  (hom A a x).isEquiv (hom A b x) (f.app x)

def fiberwise (A : Ty sig n m) (a b f : Tm sig n m) :=
  Ty.pi A ((outgoing A a).isEquiv (outgoing A b) f.expand)

theorem fiberwise_sub (A : Ty sig n m) (a b f : Tm sig n m) (σ : TSub sig n m l) :
    (fiberwise A a b f).sub σ = fiberwise (A.sub σ) (a.sub σ) (b.sub σ) (f.sub σ) := by
  rw [fiberwise, Ty.sub, Ty.isEquiv_sub, outgoing_sub, outgoing_sub, Tm.expand_sub]
  rfl

def atObject (K : HasType B Γ k (fiberwise A a b f)) (X : HasType B Γ x A) :
    Witness B Γ (componentEquiv A a b f x) := by
  have r := Derivation.app K X
  rw [Ty.isEquiv_sub, outgoing_inst, outgoing_inst, Tm.expand_inst] at r
  exact r.witness

def cancel (F : HasType B Γ f (A.arrow D)) (K : Witness B Γ (A.isEquiv D f))
    (X : HasType B Γ x A) (Y : HasType B Γ y A)
    (p : Path B Γ D (f.app x) (f.app y)) : Path B Γ A x y := by
  let q := F.applyArrow Y
  let h := F.fiber q
  let l := F.fiberPair X p.typed
  let r := F.fiberPair Y (.introId q)
  let z := (K.atFiber q).join l r
  have v := h.newest
  rw [Ty.fiber_sub] at v
  let e := z.onBody (D := A) (d := .fst (.var 0)) (.fst v)
  exact e.changeEnds
    (.fstBeta X.regular.out h.openSigma.2 X (by rw [Ty.fiberField_inst]; exact p.typed))
    (.fstBeta Y.regular.out h.openSigma.2 Y (by rw [Ty.fiberField_inst]; exact .introId q))

def evaluate (X : HasType B Γ a A) (Y : HasType B Γ b A)
    (F : HasType B Γ f (Yoneda.maps A a (outgoing A b))) :
    Edge B Γ A b a (Yoneda.atId a f) := by
  refine ⟨Y,X,?_⟩
  rw [← outgoing_inst]
  exact Yoneda.value X F

/-- Choose a preimage of 1_b at b. Yoneda gives one inverse law.
For the second law cancel at a after whiskering and associativity. -/
def atPair (S : HasType B Γ c (isSegal A)) (X : HasType B Γ a A) (Y : HasType B Γ b A)
    (F : HasType B Γ f (Yoneda.maps A a (outgoing A b)))
    (L : Witness B Γ (componentEquiv A a b f a)) (R : Witness B Γ (componentEquiv A a b f b)) :
    Witness B Γ (bi A c b a (Yoneda.atId a f)) := by
  let u := evaluate X Y F
  let r := R.preimage (idEdge Y).arrow
  let v := Edge.mk X Y r.1.typed
  let p := (Yoneda.precompose S.witness X Y F v).reverse.concat r.2
  let vu := composeEdge S v u
  let t := Yoneda.precompose S.witness X Y F vu
  let j := (composition S (idEdge Y) u).postAp p.typed u.arrow
  let e := t.concat ((associativity S u v u).concat (j.witness.concat (rightUnit S.witness u)))
  have m := Yoneda.mapAt F X
  rw [fiberAt, outgoing_inst] at m
  let q := cancel m L vu.arrow (idEdge X).arrow e
  exact Common.witness ⟨S,u,v,p,q⟩

end Represented

def theorem1011 (S : HasType B Γ c (isSegal A)) (X : HasType B Γ a A) (Y : HasType B Γ b A)
    (F : HasType B Γ f (Yoneda.maps A a (outgoing A b)))
    (K : HasType B Γ k (Represented.fiberwise A a b f)) :
    Witness B Γ (bi A c b a (Yoneda.atId a f)) :=
  Represented.atPair S X Y F (Represented.atObject K X) (Represented.atObject K Y)

def theorem1011Rezk (S : HasType B Γ c (isSegal A)) (T : Witness B Γ (complete A c))
    (X : HasType B Γ a A) (Y : HasType B Γ b A)
    (F : HasType B Γ f (Yoneda.maps A a (outgoing A b)))
    (K : HasType B Γ k (Represented.fiberwise A a b f)) :
    Path B Γ A b a :=
  let u := introIso S (Represented.evaluate X Y F) (theorem1011 S X Y F K).typed
  ((idtoisoEquiv T Y X (identityIso S Y).typed).preimage u).1

end RSTT.RezkComparison.Internal
