import RezkComparison.Groupoid
namespace RSTT.RezkComparison.Fillers
open RSTT.Simplicial RSTT.Simplicial.Segal RSTT.Ordinary Internal
variable {n m l : Nat} {decls : List (Arity sig)} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l} {A D E : Ty sig n m} {x y z f g h a b c : Tm sig n m} {P Q : Ty sig n (m+1)} {σ : TSub sig n m l}
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

/-- A homotopy retraction expressed by two open bodies. -/
structure R (B : Base (Language.mk theory decls) n) (Γ : Ctx sig n m) (A D : Ty sig n m) where
  src : IsType B Γ A
  tgt : IsType B Γ D
  i : Witness B (Γ.snoc A) (D.sub TSub.shift)
  r : Witness B (Γ.snoc D) (A.sub TSub.shift)
  law : Path B (Γ.snoc A) (A.sub TSub.shift) (r.term.sub (TSub.shift.snoc i.term)) (.var 0)

namespace R

def contract (w : R B Γ A D) (u : Contr B Γ D) : Contr B Γ A := by
  refine contractRetract (f := w.i.term.lam) (g := w.r.term.lam)
    (.lam w.src w.i.typed) (.lam w.tgt w.r.typed) ?_ u
  have p := w.r.typed.replace ((TypedSubst.shift w.src.extend).lift
    (w.tgt.wk w.src).extend (.tyRefl (w.tgt.wk w.src)))
  have b := w.i.typed.replace ((TypedSubst.shift w.src.extend).lift
    (w.src.wk w.src).extend (.tyRefl (w.src.wk w.src)))
  simp only [Judgment.sub,Ty.shift_sub] at p b
  have l := Derivation.piBeta (w.tgt.wk w.src) p w.i.typed
  have k := Derivation.piBeta (w.src.wk w.src) b w.src.newest
  have h (t : Tm sig n (m+1)) (a : Tm sig n (m+1)) :
      (t.sub TSub.shift.lift).sub (TSub.one a) = t.sub (TSub.shift.snoc a) := by
    rw [Tm.sub_comp, show TSub.shift.lift.comp (TSub.one a) = (TSub.shift.snoc a : TSub sig n (m+1) (m+1)) from
      TSub.lift_one (TSub.shift.snoc a)]
  have k' : (TSub.shift.snoc (.var 0) : TSub sig n (m+1) (m+1)) = Tm.var := by
    funext j; cases j using Fin.cases <;> rfl
  rw [Ty.drop_inst,h] at l
  rw [Ty.drop_inst,h,k',Tm.sub_id] at k
  have t : HasType B Γ w.r.term.lam (D.arrow A) := .lam w.tgt w.r.typed
  exact w.law.changeEnds (l.sym.trans ((t.wkArrow w.src).arrowCongr k.sym)) (.refl w.src.newest)
end R

structure Both (B : Base (Language.mk theory decls) n) (Γ : Ctx sig n m) (A D : Ty sig n m) where
  to : R B Γ A D
  back : R B Γ D A

theorem skip (x : Tm sig n m) (y : Tm sig n (m+1)) :
    (x.sub TSub.shift).sub (TSub.shift.snoc y) = x.sub TSub.shift := by
  rw [Tm.sub_comp]
  rfl

def invert (u : Witness B Γ (A.isEquiv D f)) (_d : IsType B Γ D) :
    HasType B (Γ.snoc D) u.term.expand.fst.fst (A.sub TSub.shift) := by
  have t := u.typed.expand
  exact .fst (.fst t)

def both (i : HasType B Γ f (A.arrow D)) (d : IsType B Γ D) (u : Witness B Γ (A.isEquiv D f)) :
    Both B Γ A D := by
  let t := i.regular.out.openPi.1
  let v := invert u d
  refine ⟨⟨t,d,i.expand.witness,v.witness,?_⟩, ⟨d,t,v.witness,i.expand.witness,?_⟩⟩
  · have k : HasType B (Γ.snoc A) ((u.term.sub TSub.shift).app f.expand)
        (((A.sub TSub.shift).fiber (D.sub TSub.shift) (f.sub TSub.shift) f.expand).isContr) := by
      have k := u.typed.expand.replace ((TypedSubst.shift t.extend).snoc i.expand)
      have sk (C : Ty sig n m) : (C.sub TSub.shift).sub (TSub.shift.snoc f.expand) = C.sub TSub.shift := by
        rw [Ty.sub_comp]; rfl
      simp only [Judgment.sub,Ty.isContr_sub,Ty.fiber_sub,sk] at k
      simp only [Tm.expand,Tm.sub,skip] at k
      exact k
    let h : Contr B (Γ.snoc A) ((A.sub TSub.shift).fiber (D.sub TSub.shift) (f.sub TSub.shift) f.expand) := k.witness
    let j := h.center.regular.out.openSigma.2
    have r : HasType B (Γ.snoc A) (.refl f.expand)
        (((D.sub TSub.shift).fiberField (f.sub TSub.shift) f.expand).sub (TSub.one (.var 0))) := by
      rw [Ty.fiberField_inst]; exact .introId i.expand
    let e := h.join h.center (.pair (t.wk t) j t.newest r)
    have p := e.onBody (D := A.sub TSub.shift) (d := (Tm.var 0).fst)
      (by exact .fst h.center.regular.out.newest)
    rw [Tm.sub, Tm.sub] at p
    have w := p.changeEnds (.refl (.fst h.center)) (.fstBeta (t.wk t) j t.newest r)
    change Path _ _ _ (u.term.expand.fst.fst.sub (TSub.shift.snoc f.expand)) _
    simp only [Tm.expand, Tm.sub, skip]
    exact w
  · have p := Derivation.snd (Derivation.fst u.typed.expand)
    rw [Ty.fiberField_inst] at p
    change Path _ _ _ (f.expand.sub (TSub.shift.snoc u.term.expand.fst.fst)) _
    simp only [Tm.expand, Tm.sub, skip]
    exact p.witness

/-- Apply the map to a pair of variables, leaving the first coordinate fixed. -/
def liftFields {b : Tm sig n (m+2)} (t : IsType B Γ A) (p : IsType B (Γ.snoc A) P)
    (q : IsType B (Γ.snoc A) Q) (u : HasType B ((Γ.snoc A).snoc P) b (Q.sub TSub.shift)) :
    HasType B ((Γ.snoc A).snoc P) (.pair (.var 1) b) ((Ty.sigma A Q).sub (TSub.shift.comp TSub.shift)) := by
  have k := (Derivation.sigmaF t q).wk t
  have v := k.wk p
  simp only [Judgment.sub,Ty.sub,Ty.sub_comp, TSub.lift_comp] at v
  have a := t.newest.wk p
  simp only [Judgment.sub,Ty.sub_comp] at a
  refine .pair v.openSigma.1 v.openSigma.2 a ?_
  rw [Ty.sub_comp, show (TSub.shift.comp TSub.shift).lift.comp (TSub.one (.var 1)) =
      (TSub.shift : TSub sig n (m+1) (m+2)) from TSub.lift_one TSub.shift]
  exact u

def up (t : IsType B Γ A) (p : IsType B (Γ.snoc A) P) (q : IsType B (Γ.snoc A) Q)
    (w : Witness B ((Γ.snoc A).snoc P) (Q.sub TSub.shift)) :
    HasType B (Γ.snoc (.sigma A P)) (.pair (Tm.var 0).fst (w.term.sub TSub.split))
      ((Ty.sigma A Q).sub TSub.shift) := by
  have h := (liftFields t p q w.typed).replace (Derivation.sigmaF t p).splitSub
  simp only [Judgment.sub,Ty.sub_comp] at h
  exact h

def R.sigma (w : R B (Γ.snoc A) P Q) (t : IsType B Γ A) :
    R B Γ (.sigma A P) (.sigma A Q) := by
  let s := Derivation.sigmaF t w.src
  let d := Derivation.sigmaF t w.tgt
  refine ⟨s,d,(up t w.src w.tgt w.i).witness,(up t w.tgt w.src w.r).witness,?_⟩
  have j := (liftFields t w.tgt w.src w.r.typed).termCongr d.fieldsRoundTrip
  rw [Ty.sub_id,Tm.sub_id, ← Tm.sub_comp] at j
  let k := (TypedSubst.shift w.src.extend).snoc w.i.typed
  have h := j.replace k
  let u := w.law.onBody (D := (Ty.sigma A P).sub (TSub.shift.comp TSub.shift))
    (d := .pair (.var 2) (.var 0)) (by
      have z := (liftFields t w.src w.src w.src.newest).replace
        ((TypedSubst.shift w.src.extend).lift (w.src.wk w.src).extend (.tyRefl (w.src.wk w.src)))
      simp only [Judgment.sub,Ty.sub_comp] at z
      rw [Ty.sub_comp]
      exact z)
  simp only [Judgment.sub,Ty.sub_comp] at h
  have v := (u.changeEnds h (.refl (liftFields t w.src w.src w.src.newest))).subst s.splitSub
  rw [Ty.sub,Ty.sub_comp] at v
  simp only [Tm.sub_comp] at v
  have a := s.newest
  rw [Ty.sub] at a
  change Path _ _ _ (((Tm.var 1).pair w.r.term).sub TSub.split |>.sub
    (TSub.shift.snoc (.pair (Tm.var 0).fst (w.i.term.sub TSub.split)))) _
  rw [Tm.sub_comp]
  have eq : (((TSub.split.comp TSub.pack).comp (TSub.shift.snoc w.i.term)).comp TSub.split) =
      TSub.split.comp (TSub.shift.snoc (.pair (Tm.var 0).fst (w.i.term.sub TSub.split))) := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j => cases j using Fin.cases <;> rfl
  rw [Ty.sub,eq] at v
  exact v.changeEnds (.refl v.typed.regular.out.openPath.2.1) (.sym (.sigmaEta a))

end RSTT.RezkComparison.Fillers
