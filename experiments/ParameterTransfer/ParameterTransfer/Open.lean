import ParameterTransfer.Assignment
import ParameterTransfer.Profiles
import OpenCopy.Simplicial.Segal.Characterization

/-!
# An actual open pair of derivations and its semantic inputs

OpenCopy has domain and dependent parameter constructors. A reader takes
any derivation at the indicated stage and returns a section of the
computed type. Everything specific to 5.5 is deduced below.
-/
namespace RSTT.Simplicial.Split.Parameter.Open
open Transfer Double Families Transfer.Reedy OpenOrdinary LeanFormalizations.CompleteSegalSpaces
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

variable {n m : Nat} {B : Base theory n} {Γ : Ctx sig n m} {W E : Double.{u}}

/-- The stage-specific part of an arbitrary interpretation of the extended
syntax. It contains no assumption on Segal types or 5.5. -/
structure Reader (B : Base theory n) (Γ : Ctx sig n m) (W : Double.{u}) where
  profile : Profile.{u} (language n)
  laws : profile.Laws
  env : profile.Env m W
  code : ∀ {a}, IsType B Γ a → TypeOver W
  agrees : ∀ {a} (h : IsType B Γ a) {A}, profile.ty env a A ↔ code h = A
  read : ∀ {a t} (d : HasType B Γ t a), (code d.regular.out).Value

namespace Reader
variable (R : Reader B Γ W) {a b : Ty sig n m}

theorem computes (t : IsType B Γ a) : R.profile.ty R.env a (R.code t) :=
  (R.agrees t).mpr rfl

def arrowValue (w : Witness B Γ (a.arrow b)) {A C : TypeOver W}
    (u : R.profile.ty R.env a A) (v : R.profile.ty R.env b C) :
    (arrow A C).Value :=
  (R.agrees w.typed.regular.out).mp (R.laws.arrow u v) ▸ R.read w.typed

variable (t : IsType B Γ a)
abbrev predicate := R.code (OpenSegal.segalForm t)
abbrev condition := test (R.code t) horn₂₁InSimplex

theorem restriction :
    R.code (OpenSegal.restrictionForm t) = R.condition t :=
  (R.agrees _).mp (R.laws.criterion horn₂₁InSimplex (R.computes t))

/-- The sections come from the two open proof trees. -/
def pair :
    (arrow (R.predicate t) (R.condition t)).Value ×
    (arrow (R.condition t) (R.predicate t)).Value :=
  let h := R.computes (OpenSegal.segalForm t)
  let q := R.laws.criterion horn₂₁InSimplex (R.computes t)
  ⟨R.arrowValue (OpenSegal.theorem55 t).1 h q,
    R.arrowValue (OpenSegal.theorem55 t).2 q h⟩

def forward (x : (R.predicate t).Value) : (R.condition t).Value :=
  Geometry.useArrow (x := R.predicate t) (y := R.condition t) (R.pair t).1 x

def backward (x : (R.condition t).Value) : (R.predicate t).Value :=
  Geometry.useArrow (x := R.condition t) (y := R.predicate t) (R.pair t).2 x

theorem transfer :
    Nonempty (R.predicate t).Value ↔ Nonempty (R.condition t).Value :=
  ⟨Nonempty.map (R.forward t),Nonempty.map (R.backward t)⟩

theorem open55 :
    Nonempty (R.predicate t).Value ↔
      Triv (Fibers.total (Restriction.morphism horn₂₁InSimplex (R.code t).d.p (R.code t).name)) :=
  (R.transfer t).trans (Restriction.open_test _ _ (R.code t).d.ok)

end Reader

def start : Base theory 0 := ⟨CubeCtx.empty,[]⟩

def wf : WFContext start .nil := .nil .nil

def parameter : IsType start .nil (.domain 0) := .domainF 0 wf

def generic : HasType start (.snoc .nil (.domain 0)) (.var 0) (.domain 0) :=
  .var (.snoc wf parameter) 0

def dependent : IsType start (.snoc .nil (.domain 0)) (.depSym 0 (.var 0)) :=
  .fiberF generic

def sections : IsType start .nil (.pi (.domain 0) (.depSym 0 (.var 0))) :=
  .piF parameter dependent

/-- A reader for the two free type symbols at an assignment. -/
structure Instance (a : Assignment W) extends Reader start .nil W where
  domain : profile.ty env (.domain 0 : Ty sig 0 0) a.X
  display : profile.ty (profile.extend domain) (.depSym 0 (.var 0) : Ty sig 0 1) a.Y

namespace Instance
variable {a : Assignment W} (R : Instance a)

theorem domain_code : R.code parameter = a.X := (R.agrees _).mp R.domain

theorem product_code : R.code sections = a.sections :=
  (R.agrees _).mp (R.laws.pi R.domain R.display)

theorem criterion :
    Nonempty (R.predicate parameter).Value ↔ Nonempty (test a.X horn₂₁InSimplex).Value := by
  have h := R.transfer parameter
  unfold Reader.condition at h
  rw [R.domain_code] at h
  exact h

theorem product :
    Nonempty (R.predicate sections).Value ↔ Nonempty (test a.sections horn₂₁InSimplex).Value := by
  have h := R.transfer sections
  unfold Reader.condition at h
  rw [R.product_code] at h
  exact h

/-- X alone suffices for this specialization. Take the independent unit
family if there is no dependent symbol to use. -/
theorem segal55 (h : IsReedyFibrant (obj E))
    (M : Instance ⟨constant h,TypeOver.unit _⟩) :
    Nonempty (M.predicate parameter).Value ↔ IsSegalSpace (obj E) :=
  M.criterion.trans (tested h)

end Instance
end
end RSTT.Simplicial.Split.Parameter.Open
