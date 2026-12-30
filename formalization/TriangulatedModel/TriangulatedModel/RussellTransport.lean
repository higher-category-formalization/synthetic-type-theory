import TriangulatedModel.RussellTrunc
import TriangulatedModel.RussellSum

/-! # Substituting terms of presented types into the level zero constants -/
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

variable {Γ : Cubes.{u+1}} {g : Env} {G : Scope.Frame g Γ} {a b c d : Expr}
  {A B : Family Γ} {h : A.d.Bounded} {k : B.d.Bounded}
  {x : A.Value} {y : B.Value}
  (ha : Elab (.ty G a A h)) (hb : Elab (.ty G b B k))

include ha

theorem Elab.code_iff (x : A.Value) :
    Elab (.tm G c a A x) ↔ Elab (.tm G c a (Context.decode (A.classify h)) (A.quoteTerm h x)) := by
  refine ⟨ha.encodeTerm,fun e => ?_⟩
  have u := ha.decodeTerm e
  rw [Family.unquote_quote] at u
  exact u

theorem Elab.value_iff (s : (Context.decode (A.classify h)).Value) :
    Elab (.tm G c a (Context.decode (A.classify h)) s) ↔ Elab (.tm G c a A (A.unquoteTerm h s)) := by
  refine ⟨ha.decodeTerm,fun e => ?_⟩
  have u := ha.encodeTerm e
  rw [Family.quote_unquote] at u
  exact u

theorem Elab.intoTrunc (hc : Elab (.tm G c a A x)) :
    Elab (.tm G (.two .app (RawTrunc.first a) c) (.one .trunc a)
      (Context.decode (Truncation.Universal.trunc (A.classify h)))
      (Russell.atArgument _ _ (Truncation.Universal.unit (A.classify h)) (A.quoteTerm h x))) :=
  ha.name.truncInput (ha.encodeTerm hc)

open HomotopyPushout.Binary.Universal
include hb

theorem Elab.intoSum (hc : Elab (.tm G c a A x)) (hd : Elab (.tm G d b B y)) :
    let s := A.classify h
    let t := B.classify k
    let Z := Context.decode (HomotopyPushout.Binary.Universal.sum s t)
    Elab (.tm G (.two .app (.one .fst (RawSum.term a b)) c) (.two .sum a b) Z
      (Russell.atArgument _ Z (leftArrow s t) (A.quoteTerm h x))) ∧
    Elab (.tm G (.two .app (.one .fst (.one .snd (RawSum.term a b))) d) (.two .sum a b) Z
      (Russell.atArgument _ Z (rightArrow s t) (B.quoteTerm k y))) :=
  ha.name.sumInputs hb.name (ha.encodeTerm hc) (hb.encodeTerm hd)

omit ha hb

def either (a b c : Expr) := Expr.two .app (.one .fst (RawSum.term a b)) c
def inhabit (a c : Expr) := Expr.two .app (RawTrunc.first a) c

theorem unit_or_empty (G : Scope.Frame g Γ) :
    let t := Expr.two .sum (.basic .unit) (.basic .empty)
    let u := either (.basic .unit) (.basic .empty) (.basic .star)
    ∃ (A : Family Γ) (x : A.Value), Elab (.tm G (inhabit t u) (.one .trunc t) A x) := by
  have l := (Elab.unit (G := G)).name
  have r := (Elab.void (G := G)).name
  have c := (Elab.unit (G := G)).encodeTerm .star
  have e := (l.sumLeft r).sumLeftFn.atArgument c
  exact ⟨_,_,(l.sum r).truncInput e⟩

end Context.Russell
end RSTT.Triangulated
