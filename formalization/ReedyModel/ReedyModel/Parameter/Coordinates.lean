import ReedyModel.Parameter.Profiles

/-!
# Classifiers from the concrete coordinates of Foundation

The extension of a stage is obtained from the universal property of
comprehension. The variable and weakening clauses of the profile are
therefore consequences of Basic. Only the actual interpretation of
the type and shape operations is additional data.
-/
namespace RSTT.Simplicial.Split.Parameter.Core
open Transfer Double Families Ordinary Descent Classifying
open Coordinates (family sectionAt)
universe u
noncomputable section

def language (n : Nat) : Language where
  Ty := Ty sig n
  Tm := Tm sig n
  wk a := a.sub TSub.shift
  up t := t.sub TSub.shift
  var := .var 0
  pi := Ty.pi
  sigma := Ty.sigma
  path := Ty.path
  diagram := Ty.diagram
  applyRestriction D := .app (.restriction D) (.var 0)
  wk_diagram D a := Ty.diagram_sub D a _

variable {n m : Nat} {W : Double.{u}} {B : Base theory.bare n}
  {D : Coordinates theory.bare Split.model.{u}}

structure Stage (D : Coordinates theory.bare Split.model.{u}) (B : Base theory.bare n)
    (m : Nat) (W : Double.{u}) : Type (u+1) where
  ctx : Ctx sig n m
  wf : WFContext B ctx
  atPoint : Double.Hom W (D.obj (Coordinates.fiber wf))

namespace Stage
variable (e : Stage D B m W)

def ty (a : Ty sig n m) (A : TypeOver W) : Prop :=
  ∃ d : IsType B e.ctx a, Family.pull (D.ty (family e.wf d)) e.atPoint = A

def tm (a : Ty sig n m) (t : Tm sig n m) (A : TypeOver W) (x : A.Value) : Prop :=
  ∃ d : HasType B e.ctx t a, Element.pull (D.val (sectionAt e.wf d)) e.atPoint =
    ⟨A.d,x.map⟩

variable {e} {a b : Ty sig n m} {t : Tm sig n m} {A C : TypeOver W}

theorem ty.read (L : D.Basic) (d : e.ty a A) (h : IsType B e.ctx a) :
    Family.pull (D.ty (family e.wf h)) e.atPoint = A := by
  obtain ⟨k,p⟩ := d
  exact (congrArg (fun r => Family.pull r e.atPoint)
    (L.tyRaw (A := family e.wf h) (B := family e.wf k) rfl)).trans p

variable (L : D.Basic)
include L in
theorem pair (d : e.ty a A) :
    ∃ f : Double.Hom A.total (D.obj (family e.wf d.choose).snoc),
      Double.Hom.comp (D.proj (family e.wf d.choose)) f = e.atPoint.comp A.projection ∧
      Element.pull (D.val (family e.wf d.choose).last) f = A.newest := by
  have h : Split.model.tp A.newest = Split.model.subTy (D.ty (family e.wf d.choose))
      (e.atPoint.comp A.projection) := by
    refine (Split.model.tp_q A).trans ?_
    exact congrArg (fun x => Family.pull x A.projection) d.choose_spec.symm
  obtain ⟨v,p,q,_⟩ := L.pair _ _ _ h
  exact ⟨v,p,q⟩

def extend (d : e.ty a A) : Stage D B (m+1) A.total :=
  ⟨_,.snoc e.wf d.choose,(pair L d).choose⟩

theorem newest (d : e.ty a A) :
    (extend L d).tm (a.sub TSub.shift) (.var 0) (A.pull A.projection) (fresh A) :=
  ⟨.var (extend L d).wf 0,(pair L d).choose_spec.2⟩

theorem weaken (d : e.ty a A) (h : e.ty b C) :
    (extend L d).ty (b.sub TSub.shift) (C.pull A.projection) := by
  obtain ⟨k,rfl⟩ := h
  let U := family e.wf d.choose
  let V := family e.wf k
  have changeBase : Family.pull (D.ty V) (D.proj U) = D.ty (V.pull U.projection) := by
    have q := L.code U.projection V
    rw [L.projection] at q
    exact q
  have raw : (V.pull U.projection).expr = b.sub TSub.shift := by
    change (b.ps Point.var).sub TSub.shift = _
    rw [Ty.ps_id]
  refine ⟨k.wk d.choose,?_⟩
  have eq := changeBase.trans (L.tyRaw (B := family (extend L d).wf
    (show IsType B (extend L d).ctx (b.sub TSub.shift) from k.wk d.choose)) raw)
  exact (congrArg (fun x => Family.pull x (extend L d).atPoint) eq.symm).trans
    (congrArg (Family.pull (D.ty V)) (pair L d).choose_spec.1)

theorem older (d : e.ty a A) {x : C.Value} (h : e.tm b t C x) :
    (extend L d).tm (b.sub TSub.shift) (t.sub TSub.shift) (C.pull A.projection)
      (x.pull A.projection) := by
  obtain ⟨k,hk⟩ := h
  let U := family e.wf d.choose
  let v := sectionAt e.wf k
  have changeBase : Element.pull (D.val v) (D.proj U) = D.val (v.pull U.projection) := by
    have q := L.value U.projection v
    rw [L.projection] at q
    exact q
  have raw : (v.pull U.projection).expr = t.sub TSub.shift := by
    change (t.ps Point.var).sub TSub.shift = _
    rw [Tm.ps_id]
  have tp : (v.pull U.projection).tp = b.sub TSub.shift := by
    change (b.ps Point.var).sub TSub.shift = _
    rw [Ty.ps_id]
  refine ⟨k.wk d.choose,?_⟩
  have eq := changeBase.trans (L.tmRaw (b := sectionAt (extend L d).wf
    (show HasType B (extend L d).ctx (t.sub TSub.shift) (b.sub TSub.shift) from k.wk d.choose))
    raw tp)
  exact (congrArg (fun z => Element.pull z (extend L d).atPoint) eq.symm).trans
    ((congrArg (Element.pull (D.val v)) (pair L d).choose_spec.1).trans
      (congrArg (fun z => Element.pull z A.projection) hk))

end Stage

def profile (B : Base theory.bare n) (L : D.Basic) : Profile.{u} (language n) where
  Env := Stage D B
  ty := Stage.ty
  tm := Stage.tm
  extend := Stage.extend L

end
end RSTT.Simplicial.Split.Parameter.Core
