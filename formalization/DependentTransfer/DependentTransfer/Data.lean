import RelativeYoneda

namespace RSTT.Simplicial.Split.External.DepTransfer
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
open Segal.Yoneda
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
set_option maxRecDepth 4096

/- D, Q over D, and a separate ambient type X. The coslice comparison
is a function variable so that Q need only exist over one fixed domain. -/
abbrev profile := slots ++ [Free.slot]
abbrev B := arityBase (language profile) Free.slot
abbrev X : Ty sig 0 0 := .symbol 2 Point.var Tm.var
abbrev X₁ := X.sub TSub.shift
abbrev X₂ := X₁.sub TSub.shift
abbrev D₂ := shiftA.sub TSub.shift
abbrev C := coslice X₂ (.var 0)
abbrev K := C.arrow D₂
abbrev context := (ctx.snoc X₁).snoc K

def valid : (language profile).Valid := .snoc External.valid (.nil WF.nil)
def Xform : IsType B ctx X₁ := (Ordinary.generic valid (D := Free.slot) (i := 2) rfl).wk
  (cf.append [Free.slot])
def atX : HasType B (ctx.snoc X₁) (.var 0) X₂ := Xform.newest
def domain : IsType B (ctx.snoc X₁) C := (rootTyped atX).regular.out
def arrow : IsType B (ctx.snoc X₁) K :=
  .piF domain (((carrierForm.append [Free.slot]).wk (cf.append [Free.slot])).wk Xform |>.wk domain)
def basePoint : HasType B context (.var 1) (X₂.sub TSub.shift) := atX.wk arrow

def old : Covariant B ctx shiftA shiftP :=
  ⟨givenCov.family.append [Free.slot],⟨_,givenCov.proof.typed.append [Free.slot]⟩⟩

abbrev P := pullFamily ((shiftP.sub (TSub.lift TSub.shift)).sub (TSub.lift TSub.shift)) ((Tm.var 0).expand)

def cov : Covariant B context (coslice (X₂.sub TSub.shift) (.var 1)) P :=
  ((old.wk Xform).wk arrow).pull (d := (Tm.var 0).expand) arrow.newest.expand

variable (I J : Input.{u}) (a : Hom terminal I.X)
  (h : IsReedyLeftFibration (map J.p))

def model : Open.Model.{u} profile :=
  ⟨valid,Table.snoc (@Model.table _ J.model) (FreeSegal.entry I.h),
    Admissible.append J.model.ok (FreeSegal.entry I.h) .nil⟩

theorem keeps : Table.Extends (@J.model.table) (@Model.table _ (model I J)) :=
  Table.snoc_extends _ _

abbrev T : FamilyAt terminal.{u} := Tagged.Ty.leaf 2 (constant I.h).d (Split.forget _)
abbrev arg : (T I).Value := ⟨a,rfl⟩

abbrev env₁ := J.env h (.id terminal)
abbrev env₂ := supply (T := T I) (env₁ J h) (arg I a)

theorem xName : Named (@Model.table _ (model I J)) (env₁ J h) X₁ (T I) :=
  Named.fromEntry (t := @Model.table _ (model I J)) (Table.last slots Free.slot)
    (Table.snoc_last (@J.model.table) (FreeSegal.entry I.h))
    (ρ := Point.var) (σ := fun j => (Tm.var j).sub TSub.shift) (g := Free.empty.comp (Split.forget _))
    (Input.goes (env₁ J h) _ WF.nil _ _) (fun j => Fin.elim0 j)

theorem legal₂ : Legal (@Model.table _ (model I J)) (ctx.snoc X₁) (env₂ I J a h) :=
  extendInput (M := model I J) WF.nil ((J.legal h _).weaken (keeps I J))
    (xName I J h) (arg I a)

open Pasting
abbrev family := ((T I).pull (T I).projection).pull (fst (T I).total Pasting.Line)
abbrev out := Tagged.Ty.extension endIn (family I) (Lines.bdy I a)
abbrev U := (T I).sigma (out I a)
abbrev pivot : (U I a).Value := tuple (b := (out I a).name) (arg I a) (Lines.idArg I a)

end
end RSTT.Simplicial.Split.External.DepTransfer
