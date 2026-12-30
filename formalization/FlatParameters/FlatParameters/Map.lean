import FlatParameters.IdFiber
import FlatParameters.Paths

/-! Construction of idtoequiv entirely before invoking Axiom 1. -/
namespace RSTT.FlatParameters
open TT
namespace Canonical
variable {Γ : Env} {a b x y z p : Expr} {i j : Nat}
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

theorem equivTyped (ha : Judges Γ a (.univ i)) (hb : Judges Γ b (.univ i)) :
    Judges Γ (equivType a b) (.univ i) := by
  have v : Judges (Γ.bind (a.fn b)) (.var 0) ((a.wk 0).fn (b.wk 0)) := by
    rw [← wk_fn]
    exact .here
  have q := Judges.sigma (ha.fn hb) (invertibleTyped (ha.wk _) (hb.wk _) v)
  simp only [Nat.max_self] at q
  exact q

abbrev datum (i : Nat) :=
  Expr.pack (equivType (v 1) (v 1)) (idFn (v 1)) (identityProof i (Form.free 0) 2)

theorem datumTyped (ha : Judges Γ (v 1) (.univ i)) :
    Judges Γ (datum i) (equivType (v 1) (v 1)) :=
  .pack (equivTyped ha ha) (idTyped ha) (identityTyped ha)

theorem pathTyped (ha : Judges Γ (v 1) (.univ i)) (hb : Judges Γ (v 0) (.univ i)) :
    Judges Γ (Form.app (app₂ (Form.binary (.ind i) (Form.U i) (Form.free 0))
      (Form.lam (Form.U i) fun c => Form.lam (Form.eq (Form.free 0) c) fun _ =>
        equiv (Form.free 0) c)
      (fixed (datum i))) (Form.free 1) 2)
      ((Expr.two .ident (.var 1) (.var 0)).fn (equivType (.var 1) (.var 0))) := by
  let u := Expr.univ i
  let b := equivType (v 2) (v 0)
  have form : Judges (Γ.bind u) b (.univ i) :=
    equivTyped (ha.wk _) Judges.here
  have h := Judges.unary (.typeU i) ha form
  have d : Judges Γ (datum i) (Expr.subst 0 (.var 1) b) := datumTyped ha
  have r := d.conv (h.evaluateMotive ha (.refl ha)) (ignorePath _ _ _ _ _).symm
  have j := Judges.based (.typeU i) ha h r hb
  refine j.conv ((Judges.ident (.typeU i) ha hb).fn (equivTyped ha hb)) ?_
  exact Conv.bind (.refl _) (ignorePath u (identAt (v 2)) (equivType (v 3) (v 0)) (v 1) (v 0))

theorem mapTyped (Γ : Env) (i : Nat) :
    Judges Γ (canonicalMap i 0) (.bind .pi (.univ i) (.bind .pi (.univ i)
      ((Expr.two .ident (.var 1) (.var 0)).fn (equivType (.var 1) (.var 0))))) :=
  .lam (.typeU i) (.lam (.typeU i) (pathTyped (Judges.here.wk _) .here))

theorem typed (ha : Judges Γ a (.univ i)) (hb : Judges Γ b (.univ i)) :
    Judges Γ (idToEquiv i a b) ((Expr.two .ident a b).fn (equivType a b)) := by
  have m := (mapTyped Γ i).app ha
  rw [← sub_replace,sub,sub_fn,sub_equivType,sub] at m
  have q := m.app hb
  rw [← sub_replace,sub_fn,sub_equivType,sub] at q
  change Judges _ _ ((Expr.two .ident (sub (replaceAt 0 b) (a.wk 0)) b).fn
    (equivType (sub (replaceAt 0 b) (a.wk 0)) b)) at q
  rw [sub_replace, Expr.sub_wk] at q
  exact q

theorem axiomTyped (ha : Judges Γ a (.univ i)) (hb : Judges Γ b (.univ i)) :
    Judges Γ (axiom1 i a b) (.univ (i+1)) := by
  have r := invertibleTyped (.ident (.typeU i) ha hb) (equivTyped ha hb) (typed ha hb)
  rw [Nat.max_eq_left (Nat.le_succ _),Nat.max_eq_right (Nat.le_succ _)] at r
  exact r

theorem univalence (ha : Judges Γ a (.univ i)) (hb : Judges Γ b (.univ i)) :
    Judges Γ (.two .ua a b) (axiom1 i a b) :=
  .ua ha hb (typed ha hb)

def identityAt (i : Nat) (a : Expr) := Expr.subst 0 a (Expr.subst 1 (a.wk 0) (datum i))

theorem beta (i : Nat) (a : Expr) :
    Conv (.two .app (idToEquiv i a a) (.one .refl a)) (identityAt i a) := by
  apply Conv.trans (.two (.two .beta (.refl _)) (.refl _))
  apply Conv.trans (.two .beta (.refl _))
  change Conv (.two .app (Expr.subst 0 a (Expr.subst 1 (a.wk 0)
    (.two .app (evaluate (.two (.ind i) (.univ i) (.var 1))
      (unaryMotive (.univ i) (v 1) (equivType (v 2) (v 0))) (datum i)) (.var 0))))
    (.one .refl a)) _
  simp only [evaluate,Expr.subst,Nat.reduceBEq,Nat.reduceLT,
    Bool.false_eq_true,ite_false,ite_true,Expr.sub_wk]
  exact .ind

theorem betaMap (i : Nat) (a : Expr) :
    Conv (.one .fst (.two .app (idToEquiv i a a) (.one .refl a))) (idFn a) := by
  apply Conv.trans (.one (beta i a))
  simp only [identityAt, idFn, v, Expr.subst,Nat.reduceAdd,Nat.reduceLT,Nat.reduceBEq,
    Bool.false_eq_true,ite_false,ite_true,Expr.sub_wk]
  exact .fst

end Canonical
end RSTT.FlatParameters
