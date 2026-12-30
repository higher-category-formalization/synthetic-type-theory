import RezkComparison.IsoFields

/-! RS 10.7. Compare covariant action with based transport in an open context. -/
namespace RSTT.RezkComparison.Internal

open RSTT.Simplicial RSTT.Simplicial.Segal Ordinary

variable {decls : List (Arity sig)} {n m l : Nat}
  {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D : Ty sig n m} {P : Ty sig n (m+1)} {σ : TSub sig n m l}
  {x y z c d f g h a b u v i j k e : Tm sig n m}

set_option maxRecDepth 4096
set_option maxHeartbeats 750000


def identityIsoArrow (s : HasType B Γ c (isSegal A)) (p : HasType B Γ x A) :
    TmEq B Γ (identityIso s p).term.fst (identity x) (hom A x x) := by
  let i := idEdge p
  let v := composition s i i
  let k := leftUnit s.witness i
  let r := Derivation.refl i.arrow
  let l := (v.preTyped i.arrow).fiberPair i.arrow (k.changeEnds (v.preBeta i.arrow i.arrow).sym r).typed
  let j := (v.postTyped i.arrow).fiberPair i.arrow (k.changeEnds (v.postBeta i.arrow i.arrow).sym r).typed
  exact introIsoBeta s i (introBi s i l j)

def pathArrow (A : Ty sig n m) (c x y i e : Tm sig n m) :=
  ((idtoiso A c x y i).app e).fst

theorem pathArrow_sub (A : Ty sig n m) (c x y i e : Tm sig n m) (σ : TSub sig n m l) :
    (pathArrow A c x y i e).sub σ =
      pathArrow (A.sub σ) (c.sub σ) (x.sub σ) (y.sub σ) (i.sub σ) (e.sub σ) := by
  simp only [pathArrow, idtoiso, Tm.sub, Tm.pathMap_sub, fromObj_sub]

def pathEdge (S : HasType B Γ c (isSegal A)) (I : HasType B Γ i (isos A c x x))
    (E : HasType B Γ e (.path A x y)) : Edge B Γ A x y (pathArrow A c x y i e) :=
  let r := E.regular.out.openPath.2
  isoArrow r.1 r.2 ((idtoisoTyped S r.1 r.2 I).applyArrow E)

def pathArrowBeta (S : HasType B Γ c (isSegal A)) (X : HasType B Γ x A) :
    TmEq B Γ (pathArrow A c x x (identityIso S X).term (.refl x)) (identity x) (hom A x x) :=
  (Derivation.fstEq (idtoisoBeta S X (identityIso S X).typed)).trans (identityIsoArrow S X)

def transportLaw (A : Ty sig n m) (P : Ty sig n (m+1)) (c d x y i e u : Tm sig n m) :=
  Ty.path (fiberAt P y) (action d (pathArrow A c x y i e) u) (.transport A P x y e u)

theorem transportLaw_sub (A : Ty sig n m) (P : Ty sig n (m+1)) (c d x y i e u : Tm sig n m)
    (σ : TSub sig n m l) :
    (transportLaw A P c d x y i e u).sub σ = transportLaw (A.sub σ) (P.sub (TSub.lift σ))
      (c.sub σ) (d.sub σ) (x.sub σ) (y.sub σ) (i.sub σ) (e.sub σ) (u.sub σ) := by
  rw [transportLaw, Ty.sub, fiberAt, Ty.inst_sub, action_sub, pathArrow_sub, Tm.transport_sub]
  rfl

def transportLawForm (S : HasType B Γ c (isSegal A)) (C : Covariant B Γ A P)
    (I : HasType B Γ i (isos A c x x)) (E : HasType B Γ e (.path A x y))
    (U : HasType B Γ u (fiberAt P x)) :
    IsType B Γ (transportLaw A P c C.proof.term x y i e u) :=
  let l := C.act (pathEdge S I E) U
  .pathF l.regular.out l (C.family.transport E U)

def transportRefl (S : HasType B Γ c (isSegal A)) (C : Covariant B Γ A P)
    (X : HasType B Γ x A) (U : HasType B Γ u (fiberAt P x)) :
    Witness B Γ (transportLaw A P c C.proof.term x x (identityIso S X).term (.refl x) u) := by
  let r := pathArrowBeta S X
  let h := (InitialFiber.actionTyped C X U X).arrowCongr r
  let l := (InitialFiber.actionAt C X U X r.regular.out.2.1).sym.trans
    (h.trans (InitialFiber.actionAt C X U X (idEdge X).arrow))
  exact (C.unit X U).changeEnds l.sym (C.family.transportBeta X U).sym

def pathDrop (X : HasType B Γ x A) :
    TypedSubst B Γ ((Γ.snoc A).snoc (A.fromPoint x)) TSub.dropTwo :=
  (TypedSubst.shift X.regular.out.extend).comp (.shift X.fromPoint.extend)

def theorem107 (S : HasType B Γ c (isSegal A)) (C : Covariant B Γ A P)
    (X : HasType B Γ x A) (E : HasType B Γ e (.path A x y))
    (U : HasType B Γ u (fiberAt P x)) :
    Path B Γ (fiberAt P y) (action C.proof.term (pathArrow A c x y (identityIso S X).term e) u)
      (.transport A P x y e u) := by
  let r := pathDrop X
  have s := S.replace r
  have i := (identityIso S X).typed.replace r
  have v := U.replace r
  simp only [Judgment.sub, isSegal_sub, isos_sub, fiberAt, Ty.inst_sub] at s i v
  let M := transportLawForm s (C.sub r) i X.genericPath v
  have k : ∀ b p : Tm sig n m,
      (P.sub (TSub.lift TSub.dropTwo)).sub (TSub.lift (TSub.two b p)) = P := by
    intro b p
    have t : TSub.comp TSub.dropTwo (TSub.two b p) = Tm.var := rfl
    rw [Ty.sub_comp, TSub.lift_comp, t, TSub.lift_id, Ty.sub_id]
  have w := Witness.inductPath M (by
    change Witness B Γ ((transportLaw _ _ _ (C.proof.term.sub TSub.dropTwo) _ _ _ _ _).sub _)
    simp only [transportLaw_sub, Tm.drop_two, Ty.drop_two, k]
    exact transportRefl S C X U) E
  simp only [transportLaw_sub, Tm.drop_two, Ty.drop_two, k, Covariant.sub] at w
  exact w

end RSTT.RezkComparison.Internal
