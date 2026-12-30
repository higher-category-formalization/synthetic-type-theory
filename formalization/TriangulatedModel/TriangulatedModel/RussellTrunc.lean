import TriangulatedModel.RussellFlat

/-! # Applying the truncation primitive and opening both pairs -/
open CategoryTheory Opposite Limits
open TinyInterval.Derived
open scoped Simplicial

noncomputable section
namespace RSTT.Triangulated

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

open HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
attribute [local instance] kanQuillenModelCategory



namespace Context.Russell
open FlatParameters (Env)
open TT (Expr)
open Truncation.Universal

variable {Γ : Cubes.{u+1}} {g : Env} {G : Scope.Frame g Γ} {a b : Expr}
    {x : (universeType Γ).Value}
    (ha : Elab (.tm G a (.univ 0) (universeType Γ) x))

private theorem same {D : Display.{u+1}} {s t : Γ ⟶ D.V}
    {p : (Family.mk D s).Value} {q : (Family.mk D t).Value}
    (h : Elab (.tm G a b (Family.mk D s) p)) (e : p.val = q.val) :
    Elab (.tm G a b (Family.mk D t) q) := by
  have r : s = t := p.2.symm.trans ((congrArg (· ≫ D.p) e).trans q.2)
  subst t
  rw [← Subtype.ext e]
  exact h

include ha

theorem Elab.truncApply :
    Elab (.tm G (RawTrunc.term a) (RawTrunc.result a)
      ((lhs x).sigma (rest x)) (applied x)) := by
  have h : Elab (.tm G (.basic (.truncElim 0)) (.bind .pi (.univ 0) RawTrunc.body)
      (signature Γ) (Truncation.Universal.truncElim Γ)) := .truncElim
  rw [← RawTrunc.result_eq]
  refine same (D := ((lhs x).sigma (rest x)).d)
    (s := ((Truncation.Universal.value Γ).pull ((universeType Γ).graph x)).name)
    (t := ((lhs x).sigma (rest x)).name) (p := atName x) (q := applied x) ?_ (applied_eq x)
  exact h.app ha

theorem Elab.truncMap :
    Elab (.tm G (RawTrunc.first a) (Expr.fn a (.one .trunc a)) (lhs x) (mapTerm x)) :=
  ha.truncApply.fst

theorem Elab.truncPair :
    Elab (.tm G (RawTrunc.both a) (.bind .sigma (RawTrunc.property a) (RawTrunc.elimination a))
      ((property x).sigma (body x)) (both x)) := by
  refine same (D := ((property x).sigma (body x)).d)
    (s := ((rest x).pull ((lhs x).graph (mapTerm x))).name)
    (t := ((property x).sigma (body x)).name) (p := laws x) (q := both x) ?_ (laws_beta x)
  exact ha.truncApply.snd

theorem Elab.truncMere :
    Elab (.tm G (.one .fst (RawTrunc.both a)) (RawTrunc.property a)
      (property x) (mereTerm x)) := ha.truncPair.fst

theorem Elab.truncEvidence :
    Elab (.tm G (.one .snd (RawTrunc.both a)) (RawTrunc.evidence a)
      ((body x).pull ((property x).graph (mereTerm x))) (proofTerm x)) :=
  ha.truncPair.snd

theorem Elab.truncInput {s : (Context.decode x).Value}
    (hb : Elab (.tm G b a (Context.decode x) s)) :
    Elab (.tm G (.two .app (RawTrunc.first a) b) (.one .trunc a)
      (Context.decode (Truncation.Universal.trunc x))
      (Russell.atArgument (Context.decode x) _ (Truncation.Universal.unit x) s)) :=
  ha.truncMap.truncFn.atArgument hb

omit ha

def levelZero (c : TT.Basic) : Prop := match c with
  | .pushElim n => n = 0
  | .sumElim n => n = 0
  | .truncElim n => n = 0
  | c => A2.Ground c

theorem constants (G : Scope.Frame g Γ) (c : TT.Basic) (h : levelZero c) :
    ∃ z : A2.Term Γ, Elab (.tm G (.basic c) (TT.basicType c 0) z.type z.term) := by
  have base (d : TT.Basic) (e : A2.Ground d) :
      ∃ z : A2.Term Γ, Elab (.tm G (.basic d) (TT.basicType d 0) z.type z.term) :=
    ⟨A2.meaning Γ d e,Elab.basic d e⟩
  cases c
  case pushElim i =>
    change i = 0 at h
    subst i
    exact ⟨⟨_,OpenSpan.primitive Γ⟩,.pushElim⟩
  case sumElim i =>
    change i = 0 at h
    subst i
    exact ⟨⟨_,HomotopyPushout.Binary.Universal.sumElim Γ⟩,.sumElim⟩
  case truncElim i =>
    change i = 0 at h
    subst i
    exact ⟨⟨_,Truncation.Universal.truncElim Γ⟩,.truncElim⟩
  all_goals apply base; exact h

end Context.Russell
end RSTT.Triangulated
