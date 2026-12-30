import Foundation.RSTT.Simplicial.Covariant.DependentTotal

/-! Two contractions for dependent triples. The final coordinate may
depend on both of the preceding coordinates. -/
namespace RSTT.RezkComparison.Triples
open Ordinary Simplicial.Segal

variable {S : Signature} {T : Language S} {n m : Nat} {B : Base T n}
  {Γ : Ctx S n m} {A : Ty S n m} {P : Ty S n (m+1)} {C : Ty S n (m+2)}
  {x y z : Tm S n m}

def nested (A : Ty S n m) (P : Ty S n (m+1)) (C : Ty S n (m+2)) :=
  Ty.sigma A (.sigma P C)

def flat (A : Ty S n m) (P : Ty S n (m+1)) (C : Ty S n (m+2)) :=
  Ty.sigma (.sigma A P) (C.sub TSub.split)

def forget (z : Tm S n m) := Tm.pair z.fst z.snd.fst
def flatten (z : Tm S n m) := Tm.pair (forget z) z.snd.snd
def nest (z : Tm S n m) := Tm.pair z.fst.fst (.pair z.fst.snd z.snd)

def forgetTyped (t : HasType B Γ z (nested A P C)) :
    HasType B Γ (forget z) (.sigma A P) := by
  have p := Derivation.snd t
  rw [Ty.sub] at p
  exact .pair t.regular.out.openSigma.1 t.regular.out.openSigma.2.openSigma.1
    (.fst t) (.fst p)

def flattenTyped (t : HasType B Γ z (nested A P C)) :
    HasType B Γ (flatten z) (flat A P C) := by
  have p := Derivation.snd t
  rw [Ty.sub] at p
  let s := (forgetTyped t).regular.out
  let h := t.regular.out.openSigma.2.openSigma.2
  have e := h.typeCongr s.fieldsRoundTrip
  rw [Ty.sub_id, ← Ty.sub_comp] at e
  have f := e.replace (.two (.fst t) (.fst p))
  simp only [Judgment.sub, Ty.sub_comp _ TSub.pack, TSub.pack_two] at f
  have v := Derivation.snd p
  rw [Ty.sub_comp, TSub.lift_one_arg] at v
  exact .pair s (h.replace s.splitSub) (forgetTyped t) (.conv v f)

def nestTyped (h : IsType B ((Γ.snoc A).snoc P) C) (t : HasType B Γ z (flat A P C)) :
    HasType B Γ (nest z) (nested A P C) := by
  let s := (Derivation.fst t).regular.out
  let i := Derivation.sigmaF s.openSigma.2 h
  let x := Derivation.fst (Derivation.fst t)
  have e := i.replace (.one x.regular.ctx x)
  simp only [Judgment.sub,Ty.sub] at e
  refine .pair s.openSigma.1 i x ?_
  rw [Ty.sub]
  refine .pair e.openSigma.1 e.openSigma.2 (.snd (.fst t)) ?_
  rw [Ty.sub_comp,TSub.lift_one_arg]
  have q := Derivation.snd t
  rw [Ty.sub_comp] at q
  have e' : TSub.comp TSub.split (TSub.one z.fst) = TSub.two z.fst.fst z.fst.snd := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases <;> rfl
  rw [e'] at q
  exact q

def beta (t : HasType B Γ z (nested A P C)) :
    TmEq B Γ (nest (flatten z)) z (nested A P C) := by
  let p := t.regular.out.openSigma.2
  have q := Derivation.snd t
  rw [Ty.sub] at q
  let i := Derivation.fst t
  let j := Derivation.fst q
  let e := Derivation.fstBeta i.regular.out p.openSigma.1 i j
  let r := Derivation.sndBetaOf p.openSigma.1 i j
  let a := forgetTyped t
  let b := (flattenTyped t).regular.out.openSigma.2
  let s := a.regular.out
  have j₁ := p.openSigma.2.typeCongr s.fieldsRoundTrip
  rw [Ty.sub_id, ← Ty.sub_comp] at j₁
  have j₂ := j₁.replace (.two i j)
  simp only [Judgment.sub, Ty.sub_comp _ TSub.pack, TSub.pack_two] at j₂
  have v := Derivation.snd q
  rw [Ty.sub_comp, TSub.lift_one_arg] at v
  let d := Derivation.fstBeta s b a (.conv v j₂)
  let l := Derivation.sndBetaOf b a (.conv v j₂)
  let u := (Derivation.fstEq d).trans e
  let k := ((Derivation.sndCongr d).eqConv (p.openSigma.1.fiberEq u)).trans r
  have w := l.eqConv (.tySym j₂)
  have eq := q.regular.out.openSigma.2.pairCongr k.sym (b' := (flatten z).snd) (by
    rw [Ty.sub_comp, TSub.lift_one_arg]
    exact w.sym)
  apply Derivation.sym
  refine (Derivation.sigmaEta t).trans (p.pairCongr u.sym ?_)
  rw [Ty.sub]
  exact (Derivation.sigmaEta q).trans eq

theorem split_shift (C : Ty S n (m+2)) :
    (C.sub TSub.split).sub (TSub.lift TSub.shift) =
    (C.sub (TSub.lift (TSub.lift TSub.shift))).sub TSub.split := by
  rw [Ty.sub_comp,Ty.sub_comp]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => cases i using Fin.cases <;> rfl

theorem flat_shift (A : Ty S n m) (P : Ty S n (m+1)) (C : Ty S n (m+2)) :
    (flat A P C).sub TSub.shift =
    flat (A.sub TSub.shift) (P.sub (TSub.lift TSub.shift)) (C.sub (TSub.lift (TSub.lift TSub.shift))) := by
  rw [flat,Ty.sub,Ty.sub,split_shift]
  rfl

theorem nested_shift (A : Ty S n m) (P : Ty S n (m+1)) (C : Ty S n (m+2)) :
    (nested A P C).sub TSub.shift =
    nested (A.sub TSub.shift) (P.sub (TSub.lift TSub.shift)) (C.sub (TSub.lift (TSub.lift TSub.shift))) := by
  rw [nested,Ty.sub,Ty.sub]
  rfl


def restore (z x : Tm S n m) := Tm.pair z.fst (.pair z.snd x)

def restoreTyped (h : IsType B ((Γ.snoc A).snoc P) C)
    (t : HasType B Γ z (.sigma A P))
    (k : HasType B Γ x ((C.sub TSub.split).sub (TSub.one z))) :
    HasType B Γ (restore z x) (nested A P C) := by
  let i := Derivation.sigmaF t.regular.out.openSigma.2 h
  let a := Derivation.fst t
  have e := i.replace (.one a.regular.ctx a)
  simp only [Judgment.sub,Ty.sub] at e
  refine .pair t.regular.out.openSigma.1 i a ?_
  rw [Ty.sub]
  refine .pair e.openSigma.1 e.openSigma.2 (.snd t) ?_
  rw [Ty.sub_comp,TSub.lift_one_arg]
  have e' : TSub.comp TSub.split (TSub.one z) = TSub.two z.fst z.snd := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases <;> rfl
  rw [Ty.sub_comp,e'] at k
  exact k

def restoreBeta (h : IsType B ((Γ.snoc A).snoc P) C)
    (t : HasType B Γ z (.sigma A P))
    (k : HasType B Γ x ((C.sub TSub.split).sub (TSub.one z))) :
    TmEq B Γ (forget (restore z x)) z (.sigma A P) := by
  let i := Derivation.sigmaF t.regular.out.openSigma.2 h
  let a := Derivation.fst t
  have e := i.replace (.one a.regular.ctx a)
  simp only [Judgment.sub,Ty.sub] at e
  have e' : TSub.comp TSub.split (TSub.one z) = TSub.two z.fst z.snd := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases <;> rfl
  rw [Ty.sub_comp,e'] at k
  have r : HasType B Γ x ((C.sub (TSub.lift (TSub.one z.fst))).sub (TSub.one z.snd)) := by
    rw [Ty.sub_comp,TSub.lift_one_arg]; exact k
  let l := Derivation.fstBeta e.openSigma.1 e.openSigma.2 (.snd t) r
  have b : HasType B Γ (.pair z.snd x) ((Ty.sigma P C).sub (TSub.one z.fst)) := by
    rw [Ty.sub]; exact .pair e.openSigma.1 e.openSigma.2 (.snd t) r
  let f := Derivation.fstBeta a.regular.out i a b
  have g := Derivation.sndBetaOf i a b
  rw [Ty.sub] at g
  let p := (Derivation.fstEq g).trans l
  exact ((t.regular.out.openSigma.2.pairCongr f.sym p.sym).sym).trans (.sym (.sigmaEta t))

def retract {x : Tm S n (m+2)} (h : HasType B ((Γ.snoc A).snoc P) x C) (s : Contr B Γ (nested A P C)) :
    Contr B Γ (.sigma A P) := by
  let v := s.center.regular.out.openSigma
  let l := Derivation.sigmaF v.1 v.2.openSigma.1
  let i := Derivation.sigmaF v.1 v.2
  have k := i.wk l
  rw [Judgment.sub, Ty.sub, Ty.sub] at k
  have t := l.newest
  rw [Ty.sub] at t
  have a := i.newest
  rw [Ty.sub,Ty.sub] at a
  let q := h.replace l.splitSub
  have j : HasType B (Γ.snoc (.sigma A P)) (x.sub TSub.split)
      (((C.sub (TSub.lift (TSub.lift TSub.shift))).sub TSub.split).sub (TSub.one (.var 0))) := by
    rw [← split_shift, Ty.reopen]
    exact q
  have d : JudgmentalRetract B Γ (.sigma A P) (nested A P C)
      (.lam (restore (.var 0) (x.sub TSub.split))) (.lam (forget (.var 0))) := by
    refine .ofBodies ?_ ?_ ?_
    · rw [nested_shift]; exact restoreTyped k.openSigma.2.openSigma.2 t j
    · rw [Ty.sub]; exact forgetTyped a
    · rw [Ty.sub]; exact restoreBeta k.openSigma.2.openSigma.2 t j
  exact d.contract s

open Simplicial

section
variable {decls : List (Arity sig)} {B : Base (Language.mk theory decls) n}
  {Γ : Ctx sig n m} {A : Ty sig n m} {P : Ty sig n (m+1)} {C : Ty sig n (m+2)}

def contract (s : Contr B Γ (.sigma A P)) (t : Contr B ((Γ.snoc A).snoc P) C) :
    Contr B Γ (nested A P C) := by
  let p := s.center.regular.out
  let h := t.center.regular.out
  let n := Derivation.sigmaF p.openSigma.1 (.sigmaF p.openSigma.2 h)
  let w := t.subst p.splitSub
  rw [Ty.isContr_sub] at w
  let u := DependentTriangle.sigmaContr s w
  let l : IsType B Γ (flat A P C) := u.center.regular.out
  have i := n.newest
  have j := l.newest
  have k := n.wk l
  rw [Ty.sub,Ty.sub] at i
  rw [flat_shift] at j
  rw [Judgment.sub,Ty.sub,Ty.sub] at k
  have d : JudgmentalRetract B Γ (nested A P C) (flat A P C)
      (.lam (flatten (.var 0))) (.lam (nest (.var 0))) := by
    refine .ofBodies ?_ ?_ ?_
    · rw [flat_shift]; exact flattenTyped i
    · rw [nested_shift]; exact nestTyped k.openSigma.2.openSigma.2 j
    · rw [nested_shift]; exact beta i
  exact d.contract u

end
end RSTT.RezkComparison.Triples
