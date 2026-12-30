import OpenReedy.Basic

/-!
# Descent of open readings along judgmental equalities

Direct soundness supplies a shared section in the left fiber. Reading
that section at the right-hand type is justified by comparison of names.
-/
namespace RSTT.Simplicial.Split.Open
open Ordinary Transfer Transfer.Double Families Geometry
open Tagged (Elem)
noncomputable section
universe u

open Classifying Descent Descent.Coordinates
namespace Model
variable {L : Profile} (M : Model.{u} L) {Γ Δ : Context (language L)}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

theorem types {A C : Code Γ} (p : TyEq Γ.base Γ.tel A.expr C.expr) :
    M.typeAt A = M.typeAt C := by
  obtain ⟨T,u,v⟩ := (M.result p).2 (M.legal Γ)
  exact ((M.typeName A).agree u Γ.wf.wf A.ok).trans (v.agree (M.typeName C) Γ.wf.wf C.ok)

theorem converts {a b : Classifying.Value Γ} (p : a.expr = b.expr)
    (q : TyEq Γ.base Γ.tel a.tp b.tp) : M.termAt a = M.termAt b := by
  have k := M.valueRead b
  rw [← p] at k
  refine (M.valueRead a).agree k Γ.wf.wf ?_ a.ok
  rw [M.valueType,M.valueType]
  exact M.types (A := a.code) (C := b.code) q

theorem terms {a b : Classifying.Value Γ} (q : TyEq Γ.base Γ.tel a.tp b.tp)
    (p : TmEq Γ.base Γ.tel a.expr b.expr a.tp) : M.termAt a = M.termAt b := by
  obtain ⟨s,u,v⟩ := Agrees.atName ((M.result p).2 (M.legal Γ)) Γ.wf.wf a.code.ok (M.typeName a.code)
  have r := (M.valueRead a).agree u Γ.wf.wf ((M.valueType a).trans (Tagged.Ty.elem_type _ _).symm) a.ok
  have k := (M.valueRead b).agree v Γ.wf.wf ((M.valueType b).trans
    ((M.types (A := a.code) (C := b.code) q).symm.trans (Tagged.Ty.elem_type _ _).symm)) b.ok
  exact r.trans k.symm

theorem coherent : M.coords.Coherent where
  toBasic := M.basic
  convert := by
    intro Γ a b p q _
    exact congrArg Tagged.Elem.forget (M.converts (a := a) (b := b) p q)

theorem laws : M.coords.Laws where
  toBasic := M.basic
  tyEq := by
    intro Γ A C p
    exact congrArg Tagged.Ty.forget (M.types (A := A) (C := C) p)
  tmEq := by
    intro Γ a b p
    exact congrArg Tagged.Elem.forget (M.terms (a := a) (b := b) p.ty p.eq)

variable {n m : Nat} {D : Base (language L) n} {G : Ctx sig n m}
  {A C : Ty sig n m} {x y : Tm sig n m}

theorem typeEq (p : TyEq D G A C) : M.coords.TypeEq D G A C :=
  fun w a c => congrArg Tagged.Ty.forget (M.types (A := family w a) (C := family w c) p)

theorem termEq (p : TmEq D G x y A) : M.coords.TermEq D G x y A :=
  fun w a b => congrArg Tagged.Elem.forget
    (M.terms (a := sectionAt w a) (b := sectionAt w b) (.tyRefl p.regular.out.1) p)

theorem computes (p : Step D x y) : M.coords.TermEq D G x y A := by
  intro w a b
  have e : Step (stage D) x y := by
    clear a b
    induction p with
    | pi => exact .pi
    | fstPair => exact .fstPair
    | sndPair => exact .sndPair
    | ext => exact .ext
    | left h => exact .left h
    | right h => exact .right h
    | app _ i => exact .app i
    | fst _ i => exact .fst i
    | snd _ i => exact .snd i
    | eval _ i => exact .eval i
  have h : (M.termAt (sectionAt w a)).type = (M.termAt (sectionAt w b)).type := by
    rw [M.valueType,M.valueType]
    exact M.tyRaw rfl
  have d := (M.valueRead (sectionAt w a)).step (substitution (@M.table)) w.wf e
  exact congrArg Tagged.Elem.forget (d.agree (M.valueRead (sectionAt w b)) w.wf h b)

end Model
end
end RSTT.Simplicial.Split.Open
