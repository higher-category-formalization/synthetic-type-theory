import MRsk.Checker

/-!
# Independent endpoint and body checks

The inequalities below distinguish raw terms. They make no claim about
non-derivability of judgmental equalities or their interpretation in a model.
-/
namespace MRsk.Tests
open RSTT RSTT.Ordinary RSTT.Simplicial

example : (check ⟨1, 0, 0⟩).isSome = true := rfl
example : (check ⟨0, 1, 0⟩).isSome = false := rfl
example : (check ⟨1, 1, 0⟩).isSome = false := rfl
example : (check ⟨0, 0, 0⟩).isSome = false := rfl

variable {p : Program} (c : Checked p)

abbrev loopTy := Segal.hom A x x
abbrev loopCtx := Γ.snoc loopTy
abbrev f : Tm sig 0 2 := .var 0
abbrev oldX : Tm sig 0 2 := x.sub TSub.shift
abbrev weakened (p : Program) := p.idTerm.sub TSub.shift

/-- In x, f : hom A x x, the last variable and the weakened checked
term have identical types. Both pass the two endpoint equations. -/
def freeLoop : Segal.Edge B loopCtx A₂ oldX oldX f := by
  let d := Segal.homForm variableX variableX
  refine ⟨variableX.wk d, variableX.wk d, ?_⟩
  rw [← Segal.hom_sub]
  exact d.newest

def checkedLoop : Segal.Edge B loopCtx A₂ oldX oldX (weakened p) := by
  have t : HasType B Γ p.idTerm (Segal.hom A x x) := c.type_eq ▸ c.typed
  exact (Segal.Edge.mk c.xTyped c.xTyped t).wk t.regular.out

def endpoints {g : Tm sig 0 2} (e : Segal.Edge B loopCtx A₂ oldX oldX g) :
    TmEq B loopCtx (.eval g zero) oldX A₂ × TmEq B loopCtx (.eval g one) oldX A₂ :=
  ⟨e.start typedZero ⟨WF.nil, .refl typedZero⟩, e.finish typedOne ⟨WF.nil, .refl typedOne⟩⟩

example := endpoints freeLoop
example := endpoints (checkedLoop c)

theorem differentTerm (p : Program) : f ≠ weakened p := by
  intro h
  cases h

theorem differentOpenBody (p : Program) :
    f.openSection ≠ (weakened p).openSection := by
  intro h
  cases h

/-- In x, y : A, evaluating the weakened source at the right endpoint
still yields x. Reusing it for hom A x y would require an extra equality. -/
def constantFinish : TmEq B Γ₂ (.eval (weakened p) one) oldX A₂ :=
  (c.atPoint typedOne).wk c.xTyped.regular.out

theorem differentEnd : oldX ≠ (Tm.var 0 : Tm sig 0 2) := by
  intro h
  cases h

def requiredEquality (wrong : HasType B Γ₂ (weakened p) p.hom) :
    TmEq B Γ₂ oldX (.var 0) A₂ := by
  have e := Program.hom_eq c.left_eq c.right_eq
  rw [e] at wrong
  let u : Segal.Edge B Γ₂ A₂ oldX (.var 0) (weakened p) := ⟨argument 1, argument 0, wrong⟩
  exact (constantFinish c).sym.trans (u.finish typedOne ⟨WF.nil, .refl typedOne⟩)

end MRsk.Tests
