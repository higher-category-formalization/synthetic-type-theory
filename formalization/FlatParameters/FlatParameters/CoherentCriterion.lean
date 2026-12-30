import FlatParameters.LocalCriterion
import FlatParameters.FourConditions
import FlatParameters.TestMixed

/-! Reduce uniqueness of a full coherent selection to the indicated
comparison over all lines and starting points. There is no flatness
restriction on the parameters of the comparison. -/
namespace RSTT.FlatParameters.LocalSelection
open TT Derivation
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

variable {Γ : Env} {x b h t r : Expr} {i : Nat}

def assemble (i : Nat) (x b t : Expr) :=
  Mixed.product i x (.bind .lam x b) (Canonical.idFn x) (.bind .lam x t)

theorem assembleTyped (hx : Judges Γ x (.univ (i+1)))
    (hb : Judges (Γ.bind x) b (.univ i)) (ht : Judges (Γ.bind x) t (Test.prop b)) :
    Judges Γ (assemble i x b t) (Test.prop (.bind .pi x b)) := by
  have p : Judges Γ (.bind .lam x b) (x.fn (.univ i)) := .lam hx hb
  have c := (Judges.lam hx ht).conv (Test.pointwiseTyped hx p)
    (.bind (.refl _) (Test.propCongr (Ext.familyBeta x b).symm))
  have d := Mixed.productTyped hx p (Canonical.idTyped hx) c
  refine d.conv (Test.propTyped (.pi hx hb)) (Test.propCongr (.bind (.refl _) ?_))
  exact Conv.trans (.two (.refl _) (Ext.familyBeta x (.var 0))) (Ext.familyBeta x b)

def obligation := Expr.bind .lam edge (compared (Form.free 0) 1)
def lineType := Expr.bind .pi edge
  ((Display.eval obligation).fn (Test.prop (Display.eval Categories.lifts)))

theorem obligationTyped (Γ : Env) : Judges Γ obligation (edge.fn (.univ 0)) :=
  closed (TT.checked 120 rfl) Γ

theorem lineBeta : Conv (statement unique) lineType :=
  ((conversion _ _ 80).get (by decide +kernel)).down

theorem lineProof (Γ : Env) : Judges Γ (raw Selection.liftProof) lineType := by
  have h := edgeTyped Γ
  have u := ((obligationTyped Γ).wkFn edge).applyFn .here
  have v := ((Categories.liftsTyped Γ).wkFn edge).applyFn .here
  exact (uniqueLifts Γ).conv (.pi h (u.fn (Test.propTyped v))) lineBeta

theorem atLine (ht : Judges Γ t edge) :
    Judges Γ (.two .app (raw Selection.liftProof) t)
      ((Expr.two .app obligation t).fn (Test.prop (.two .app Categories.lifts t))) := by
  have k := (lineProof Γ).app ht
  rw [← sub_replace, sub_fn, Test.sub_prop, sub_replace, Display.evalBeta, sub_replace,
    Display.evalBeta] at k
  exact k

def compareLines (x h : Expr) := Display.sections x.power obligation (powMap x h)

def atInput (x h r : Expr) :=
  evaluate (raw Selection.liftProof) (Display.eval (powMap x h)) (Display.eval r)

def coherentProof (x h r : Expr) :=
  assemble 0 x.power (Display.sectionBody Categories.lifts (powMap x h)) (atInput x h r)

theorem coherentProp (hx : Judges Γ x (.univ 1)) (hh : Judges Γ h (x.fn (.univ 0)))
    (hr : Judges Γ r (compareLines x h)) :
    Judges Γ (coherentProof x h r) (Test.prop (Categories.coherent x h)) := by
  have f := powerAction hx hh
  have t := (f.wkFn x.power).applyFn .here
  have k := Display.sectionAt (Display.sectionWk hr x.power) (Judges.here (a:=x.power))
  have c := (atLine t).applyFn k
  exact assembleTyped hx.power (Display.sectionBodyTyped (Categories.liftsTyped _) f) c

end RSTT.FlatParameters.LocalSelection
