import OpenReedy.Determinacy

/-!
# Based identity elimination at arbitrary displays

The two arguments of the curried eliminator are opened at generic
variables and then specialized together at the origin. The annotation
determines the motive over the double context. Recovering this motive
uses determinacy of names only at formed types.
-/
namespace RSTT.Simplicial.Split.Open
open Ordinary Transfer Transfer.Double Families Geometry
open Tagged (Elem)
noncomputable section
universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {L : Profile} {t : Table.{u} L} {n m : Nat}
  {B : Stage n} {X : Double.{u}} {e : Env B m X}
  {H : Language sig} {D : Base H n} {Γ : Ctx sig n m}
  {A : Ty sig n m} {a d : Tm sig n m} {P : Ty sig n (m+2)}
  {v w : Elem X} {T : FamilyAt X}

namespace Identity

private theorem drop (t : Table.{u} L) (h : WF B.cube B.faces) (T : FamilyAt X) :
    Move (varMode (@t)) e (e.extend T) Point.var TSub.shift T.projection :=
  ⟨⟨.id h,rfl⟩,fun i => ⟨i.succ,rfl,rfl⟩⟩

theorem reflName (f : Named (@t) e A v.type) (x : Eval (@t) e a v) :
    Named (@t) e (.path A a a) (zeroPath v).type := by
  let r : v.type.Value := ⟨v.point,rfl⟩
  have q : (zeroPath v).type = v.type.identity r r :=
    congrArg (Tagged.Ty.mk (zeroPath v).tag)
      (congrArg (fun g => Hom.comp g v.point) (paths v.d).factors)
  rw [q]
  exact .path f x x

theorem spokeName (h : WF B.cube B.faces) (f : Named (@t) e A v.type) (x : Eval (@t) e a v) :
    Named (@t) (e.extend v.type) (.path (A.sub TSub.shift) (a.sub TSub.shift) (.var 0))
      (spoke v) := by
  have k := f.action (drop (@t) h v.type)
  have y := x.action (drop (@t) h v.type)
  rw [Ty.ps_id] at k
  rw [Tm.ps_id] at y
  exact .path (T := v.type.pull v.type.projection)
    (s := Sec.pull (⟨v.point,rfl⟩ : v.type.Value) v.type.projection)
    (r := Sec.var v.d.p v.type.name) k y (.var _ 0)

/-- Simultaneously specialize the endpoint and the based path. -/
def plug (a : Tm sig n m) : TSub sig n (m+2) m :=
  .comp (.lift (.one a)) (.one (.refl a))

theorem middle (a : Tm sig n m) : plug a 1 = a := by
  change (a.ren Fin.succ).sub (.one (.refl a)) = a
  rw [Tm.ren_sub]
  exact Tm.sub_id _

theorem twice (a f : Tm sig n m) :
    f.expand.expand.sub (plug a) = .app (.app f a) (.refl a) := by
  have u : TSub.comp (TSub.comp (TSub.shift : TSub sig n m (m+1)) .shift) (plug a) = Tm.var :=
    rfl
  simp only [Tm.expand,Tm.sub,Tm.sub_comp,u,Tm.sub_id]
  exact congrArg (fun y => Tm.app (.app f y) (.refl a)) (middle a)

theorem origin (h : WF B.cube B.faces) (x : Eval (@t) e a v) :
    Move (termMode (@t)) (around e v) e Point.var (plug a) ((paths v.d).origin v.point) := by
  refine ⟨⟨.id h,rfl⟩,?_⟩
  intro i
  cases i using Fin.cases with
  | zero => exact Eval.refl x
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      have g : ((around e v).vars 1).pull ((paths v.d).origin v.point) = v :=
        congrArg (Elem.mk v.tag) (congrArg (fun f => Hom.comp f v.point) (paths v.d).tgt)
      change Eval (@t) e (plug a 1) (((around e v).vars 1).pull _)
      rw [middle,g]
      exact x
    | succ i => exact Eval.var e i

end Identity

/-- A tagged dependent function read at its generic argument. -/
theorem Eval.atVar (h : WF B.cube B.faces) {Z : FamilyAt T.total} {f s}
    (y : Eval (@t) e f ((T.pi Z).elem s)) :
    Eval (@t) (e.extend T) f.expand (Z.elem (applyAt Z.name s)) := by
  have l := y.action (Identity.drop (@t) h T)
  rw [Tm.ps_id,Naturality.pi_elem] at l
  have u := Eval.app (T := T.pull T.projection) (r := Sec.var T.d.p T.name)
    l (Eval.var (e.extend T) 0)
  rw [← Naturality.applyAt_pull] at u
  exact u
/-- Read off the motive over the two binders and recover the section at
the origin. The source derivations serve only to compare duplicate names. -/
theorem Identity.parameters (h : WF B.cube B.faces)
    (j : IsType D Γ (A.jType a P)) (k : IsType D Γ (P.atPath a (.refl a)))
    (u : Named (@t) e (A.jType a P) T) (x : Eval (@t) e a v) (f : Named (@t) e A v.type)
    (c : Named (@t) e (P.atPath a (.refl a)) w.type) :
    ∃ (C : FamilyAt (spoke v).total) (s : (C.pull ((paths v.d).origin v.point)).Value),
      T = jResult v C ∧ w = (C.pull ((paths v.d).origin v.point)).elem s ∧
        Named (@t) (around e v) P C := by
  cases u with
  | pi l r =>
    cases f.agree l h j.openPi.1
    cases r with
    | pi p m =>
      cases (Identity.spokeName h f x).agree p h j.openPi.2.openPi.1
      have q := m.action (Identity.origin h x)
      rw [Ty.ps_id,Identity.plug,← Ty.sub_comp] at q
      have eq := c.agree q h k
      exact ⟨_,w.asValue eq,rfl,(w.recover eq).symm,m⟩

/-- The eliminator and its judgmental computation use one chosen section.
Both arguments are read in the generic context before specialization. -/
theorem Eval.jBeta (h : WF B.cube B.faces)
    (j : IsType D Γ (A.jType a P)) (k : IsType D Γ (P.atPath a (.refl a)))
    (u : Named (@t) e (A.jType a P) T) (x : Eval (@t) e a v) (f : Named (@t) e A v.type)
    (b : Eval (@t) e d w) (c : Named (@t) e (P.atPath a (.refl a)) w.type) :
    ∃ r : T.Value, Eval (@t) e (.j (A.jType a P) d) (T.elem r) ∧
      Eval (@t) e (.app (.app (.j (A.jType a P) d) a) (.refl a)) w := by
  obtain ⟨C,s,rfl,rfl,m⟩ := Identity.parameters h j k u x f c
  have y := Eval.elim f x m b
  refine ⟨_,y,?_⟩
  have z := ((y.atVar h).atVar h).subst (Identity.origin h x)
  rw [Tm.ps_id,Identity.twice] at z
  rw [← Paths.curried_beta (a := v.point) (C := C.name) (basedJ v.d C.d) s]
  exact z

/-- A common result family recovers a common motive by injectivity of
tagged dependent products. The two terms thus use the same choice of J. -/
theorem Eval.jCongr {A' : Ty sig n m} {a' d' : Tm sig n m} {P' : Ty sig n (m+2)}
    (h : WF B.cube B.faces)
    (j : IsType D Γ (A.jType a P)) (k : IsType D Γ (P.atPath a (.refl a)))
    (j' : IsType D Γ (A'.jType a' P')) (k' : IsType D Γ (P'.atPath a' (.refl a')))
    (u : Named (@t) e (A.jType a P) T) (x : Eval (@t) e a v) (f : Named (@t) e A v.type)
    (b : Eval (@t) e d w) (c : Named (@t) e (P.atPath a (.refl a)) w.type)
    (u' : Named (@t) e (A'.jType a' P') T) (x' : Eval (@t) e a' v) (f' : Named (@t) e A' v.type)
    (b' : Eval (@t) e d' w) (c' : Named (@t) e (P'.atPath a' (.refl a')) w.type) :
    ∃ r : T.Value, Eval (@t) e (.j (A.jType a P) d) (T.elem r) ∧
      Eval (@t) e (.j (A'.jType a' P') d') (T.elem r) := by
  obtain ⟨C,s,rfl,rfl,m⟩ := Identity.parameters h j k u x f c
  obtain ⟨C',s',q,z,m'⟩ := Identity.parameters h j' k' u' x' f' c'
  have r : (spoke v).pi C = (spoke v).pi C' := eq_of_heq (Tagged.Ty.pi_inj q).2
  have p : C = C' := eq_of_heq (Tagged.Ty.pi_inj r).2
  subst C'
  cases Tagged.Ty.elem_inj z
  exact ⟨_,.elim f x m b,.elim f' x' m' b'⟩

end
end RSTT.Simplicial.Split.Open
