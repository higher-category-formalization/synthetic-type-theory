import Foundation

/-!
# A certificate for the directed identity

After resolving names, the two branches of hom live in the ordinary
context x, y. The body of id-hom lives in x. The extra variable t is a
point and leaves both ordinary scopes unchanged. The single U parameter
is interpreted schematically by one external type slot.
-/
namespace MRsk
open RSTT RSTT.Ordinary RSTT.Simplicial

structure Program where
  left : Fin 2
  right : Fin 2
  body : Fin 1
  deriving DecidableEq, Repr

abbrev slot : Arity sig := ⟨0, 0, CubeCtx.empty, [], .nil⟩
abbrev T := Language.mk theory [slot]
abbrev B := arityBase T slot
abbrev X : Ty sig 0 0 := .symbol 0 Point.var Tm.var
abbrev Γ : Ctx sig 0 1 := .snoc .nil X
abbrev A := X.sub TSub.shift
abbrev x : Tm sig 0 1 := .var 0
abbrev Γ₂ := Γ.snoc A
abbrev A₂ := A.sub TSub.shift

def languageValid : T.Valid := .snoc (.bare theory) (.nil WF.nil)
def formation : IsType B .nil X := Ordinary.generic languageValid (D := slot) rfl
def context : WFContext B Γ := formation.extend
def variableX : HasType B Γ x A := formation.newest
def context₂ : WFContext B Γ₂ := variableX.regular.out.extend

def argument (i : Fin 2) : HasType B Γ₂ (.var i) A₂ := by
  cases i using Fin.cases with
  | zero => exact .var context₂ 0
  | succ j =>
    cases j using Fin.cases with
    | zero => exact .var context₂ 1
    | succ k => exact Fin.elim0 k

/-- The source guard t ≡ 0 and the Foundation guard 0 ≡ t are
mutually derivable. This does not identify their raw syntax. -/
def sourceLo : Shape interval := ⟨.eq (.var 0) zero, .eq (.var 0) typedZero⟩

def leftGuard : Shape.Same theory sourceLo Segal.lo :=
  ⟨⟨.symm (.hyp .here sourceLo.form)⟩, ⟨.symm (.hyp .here Segal.lo.form)⟩⟩

def boundarySame : Shape.Same theory (sourceLo.union Segal.hi) boundary₁ :=
  leftGuard.union (.refl Segal.hi)

namespace Program

/-- The two branches are still independent here. -/
def hom (p : Program) : Ty sig 0 2 :=
  .ext boundary₁ Segal.line (A₂.ps .weaken)
    (.glue (.eq zero (.var 0)) (.eq (.var 0) one) (.var p.left) (.var p.right))

def idType (p : Program) : Ty sig 0 1 := p.hom.sub (TSub.one x)
def idTerm (p : Program) : Tm sig 0 1 := .extLam Segal.line (.var p.body)

/-- Use the boundary comparison in the inclusion premise of formation. -/
def form (p : Program) : IsType B Γ₂ p.hom :=
  let d := Segal.homData (argument p.left) (argument p.right)
  .extF (boundarySame.backward.trans (.toFull _)) d.ctx d.family d.boundary

def specialize (p : Program) : IsType B Γ p.idType :=
  p.form.instantiate context variableX

theorem hom_eq {p : Program} (l : p.left = 1) (r : p.right = 0) :
    p.hom = Segal.hom A₂ (.var 1) (.var 0) := by
  unfold hom
  rw [l, r]
  rfl

theorem type_eq {p : Program} (l : p.left = 1) (r : p.right = 0) :
    p.idType = Segal.hom A x x := by
  unfold idType
  rw [hom_eq l r, Segal.hom_sub, Ty.drop_inst]
  rfl

theorem term_eq {p : Program} (b : p.body = 0) : p.idTerm = Segal.identity x := by
  unfold idTerm
  rw [b]
  rfl

/-- A fresh arrow in the unspecialized telescope. Its endpoints have
indices 2 and 1, since index 0 now names the arrow itself. -/
def arrow {p : Program} (l : p.left = 1) (r : p.right = 0) :
    Segal.Edge B (Γ₂.snoc p.hom) (A₂.sub TSub.shift) (.var 2) (.var 1) (.var 0) := by
  have f := p.form.newest
  have e := congrArg (fun D : Ty sig 0 2 => D.sub TSub.shift) (hom_eq l r)
  simp only [Segal.hom_sub] at e
  refine ⟨(argument 1).wk p.form, (argument 0).wk p.form, ?_⟩
  rw [e] at f
  exact f

end Program

/-- The ordered endpoint tests are part of the certificate. In particular,
forming the diagonal specialization alone would let reversed endpoints pass. -/
structure Checked (p : Program) where
  left_eq : p.left = 1
  right_eq : p.right = 0
  body_eq : p.body = 0
  ctx : WFContext B Γ
  xTyped : HasType B Γ x A
  homForm : IsType B Γ₂ p.hom
  start : TmEq B (Γ₂.snoc p.hom) (.eval (.var 0) zero) (.var 2) (A₂.sub TSub.shift)
  finish : TmEq B (Γ₂.snoc p.hom) (.eval (.var 0) one) (.var 1) (A₂.sub TSub.shift)
  idForm : IsType B Γ p.idType
  type_eq : p.idType = Segal.hom A x x
  typed : HasType B Γ p.idTerm p.idType
  asIdentity : TmEq B Γ p.idTerm (Segal.identity x) (Segal.hom A x x)
  genericBeta : TmEq (B.over Segal.line) (Γ.ps .weaken) p.idTerm.openSection
    (x.ps .weaken) (A.ps .weaken)

/-- The type used by introduction comes from substituting x for y
in the actual two-variable definition. The computation uses that same
introduction's body and its judgmental agreement over the boundary. -/
def certify {p : Program} (l : p.left = 1) (r : p.right = 0) (b : p.body = 0) :
    Checked p := by
  let f := Program.arrow l r
  have eq := Program.type_eq l r
  have formed : IsType B Γ (Segal.hom A x x) := eq ▸ p.specialize
  let d := formed.openExt
  let body : HasType (B.over Segal.line) (Γ.ps .weaken) (.var p.body) (A.ps .weaken) := by
    rw [b]
    exact variableX.rebase (.enter WF.nil Segal.line)
  let agree : TmEq (B.over boundary₁) (Γ.ps .weaken) (.var p.body)
      (Segal.ends (x.ps .weaken) (x.ps .weaken) (.var 0)) (A.ps .weaken) := by
    rw [b]
    exact .eta (genericMember WF.nil boundary₁) (variableX.rebase (.enter WF.nil boundary₁))
  let term : HasType B Γ p.idTerm (Segal.hom A x x) := d.intro body agree
  refine {
    left_eq := l
    right_eq := r
    body_eq := b
    ctx := context
    xTyped := variableX
    homForm := p.form
    start := f.start typedZero ⟨WF.nil, .refl typedZero⟩
    finish := f.finish typedOne ⟨WF.nil, .refl typedOne⟩
    idForm := p.specialize
    type_eq := eq
    typed := eq.symm ▸ term
    asIdentity := ?_
    genericBeta := ?_
  }
  · rw [← Program.term_eq b]
    exact .refl term
  · have rhs : (Tm.var p.body : Tm sig 1 1) = x.ps .weaken := by
      rw [b]
      rfl
    rw [← rhs]
    exact d.openIntro body agree

def check (p : Program) : Option (Checked p) :=
  if l : p.left = 1 then
    if r : p.right = 0 then
      if b : p.body = 0 then some (certify l r b) else none
    else none
  else none

def check_sound {p : Program} (h : (check p).isSome = true) : Checked p :=
  (check p).get h

theorem check_iff (p : Program) :
    (check p).isSome = true ↔ p.left = 1 ∧ p.right = 0 ∧ p.body = 0 := by
  unfold check
  split <;> simp_all
  split <;> simp_all

/-- Reindex the generic computation at any typed point in a larger
cube and tope context. Endpoints use the identity base map. -/
def Checked.beta {p : Program} (c : Checked p) {n : Nat} {D : Base T n}
    {ρ : PSub sig 0 n} (h : BaseMap B D ρ) {s : Point sig n} (t : Typed D.cube s interval) :
    TmEq D (Γ.ps ρ) (.eval (p.idTerm.ps ρ) s) (x.ps ρ) (A.ps ρ) := by
  let f : BaseMap (B.over Segal.line) D (Fin.cases s ρ) := h.assign t ⟨h.wf, .truth⟩
  have e := c.genericBeta.rebase f
  have q : PSub.comp PSub.weaken (Fin.cases s ρ) = ρ := rfl
  simp only [Judgment.ps, Tm.openSection, Tm.ps, Tm.ps_comp, Ty.ps_comp, Ctx.ps_comp, q] at e
  exact e

def Checked.atPoint {p : Program} (c : Checked p) {s : Point sig 0}
    (t : Typed B.cube s interval) : TmEq B Γ (.eval p.idTerm s) x A := by
  have e := c.beta (.id WF.nil) t
  rw [Ctx.ps_id, Tm.ps_id, Tm.ps_id, Ty.ps_id] at e
  exact e

end MRsk
