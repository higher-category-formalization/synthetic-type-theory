import FlatParameters.SelectionTest
import FlatParameters.Classification

/-! Instantiate the abstract source, evaluation and restriction with
the raw syntax under one ordinary variable A : I → U. -/
namespace RSTT.FlatParameters.LocalSelection
open TT Derivation
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

def edge := (Expr.univ 0).power
def base := Form.app (Form.free 0) Form.lo
def sections := TT.dsections (Form.free 0)
def evaluateAtZero := Form.lam sections fun f => Form.app f Form.lo
def triangles := TT.dtriangle (Form.free 0)
def restriction := TT.toBoundary (Form.free 0)

def code (f : Form) : Script := fun n => embed (f n)

def bound := Selection.boundary (code sections) (code evaluateAtZero)
def specialize (k : Script) :=
  let p := evaluate (shift 0 k.read) (sections 1) (base 1)
  Expr.two .app (evaluate p (evaluateAtZero 1) (triangles 1)) (restriction 1)

def input (k : Script → Script → Script → Script → Script → Script) :=
  (k (code sections) (code base) (code evaluateAtZero) (code triangles) (code restriction) 1).raw

def raw (k : Script) := Expr.bind .lam edge (specialize k)

theorem edgeTyped (Γ : Env) : Judges Γ edge (.univ 1) := (Judges.typeU 0).power

theorem baseTyped (Γ : Env) : Judges (Γ.bind edge) (base 1) (.univ 0) :=
  ofOld (g:=[edge]) (TT.checked 30 rfl) (Extends.empty.bind _)

theorem sectionsTyped (Γ : Env) : Judges (Γ.bind edge) (sections 1) (.univ 0) :=
  ofOld (g:=[edge]) (TT.checked 30 rfl) (Extends.empty.bind _)

theorem evalTyped (Γ : Env) : Judges (Γ.bind edge) (evaluateAtZero 1) ((sections 1).fn (base 1)) :=
  ofOld (g:=[edge]) (TT.checked 35 rfl) (Extends.empty.bind _)

theorem trianglesTyped (Γ : Env) : Judges (Γ.bind edge) (triangles 1) (.univ 0) :=
  ofOld (g:=[edge]) (TT.checked 55 rfl) (Extends.empty.bind _)

theorem rawRestriction (Γ : Env) :
    Judges (Γ.bind edge) (restriction 1) ((triangles 1).fn (TT.boundary (Form.free 0) 1)) :=
  ofOld (g:=[edge]) (TT.checked 85 rfl) (Extends.empty.bind _)

theorem boundTyped (Γ : Env) : Judges (Γ.bind edge) (bound 1).raw (.univ 0) :=
  ofOld (g:=[edge]) (TT.checked 55 rfl) (Extends.empty.bind _)

theorem boundBeta : Conv (TT.boundary (Form.free 0) 1) (bound 1).raw :=
  ((conversion _ _ 60).get (by decide +kernel)).down

theorem restrictionTyped (Γ : Env) :
    Judges (Γ.bind edge) (restriction 1) ((triangles 1).fn (bound 1).raw) :=
  (rawRestriction Γ).conv ((trianglesTyped Γ).fn (boundTyped Γ))
    (.bind (.refl _) (convWk boundBeta))

end RSTT.FlatParameters.LocalSelection
