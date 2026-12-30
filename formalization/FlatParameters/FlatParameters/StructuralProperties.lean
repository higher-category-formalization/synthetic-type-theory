import FlatParameters.JoinProperties

/-! The first three factors in the classification are independently
proposition-valued, over an ordinary base. -/
namespace RSTT.FlatParameters.SubtypeTest
open TT Derivation Categories
set_option maxRecDepth 22000
set_option maxHeartbeats 2100000

open Products
variable {Γ : Env} {a b u v x h : Expr}

def pairArg (a b : Expr) := (Test.prop a).fn ((Test.prop b).fn (Test.prop (pairOf a b)))
def pairAt (a : Expr) := Expr.bind .pi (.univ 1) (pairArg (a.wk 0) (.var 0))
def pairProof (a b u v : Expr) :=
  evaluate (evaluate (shift 1 (Selection.component 0).read) a b) u v

theorem sub_pairArg (s : Sub) (a b : Expr) :
    sub s (pairArg a b) = pairArg (sub s a) (sub s b) := by
  simp only [pairArg,sub_fn,Test.sub_prop,sub_pairOf]

theorem sub_pairAt (s : Sub) (a : Expr) : sub s (pairAt a) = pairAt (sub s a) := by
  simp only [pairAt,sub,sub_pairArg,sub_wk]; rfl

theorem pairProofTyped (ha : Judges Γ a (.univ 1)) (hb : Judges Γ b (.univ 1))
    (hu : Judges Γ u (Test.prop a)) (hv : Judges Γ v (Test.prop b)) :
    Judges Γ (pairProof a b u v) (Test.prop (pairOf a b)) := by
  have k : Judges Γ (shift 1 (Selection.component 0).read)
      (.bind .pi (.univ 1) (pairAt (.var 0))) := Selection.componentTyped.closed 1 Γ
  have s := k.app ha
  rw [← sub_replace,sub_pairAt] at s
  change Judges Γ _ (pairAt a) at s
  have t := s.app hb
  rw [← sub_replace,sub_pairArg,sub_replace,Expr.sub_wk] at t
  exact (t.applyFn hu).applyFn hv

def pointProof (x h : Expr) := Mixed.product 0 x simplicial h varying
def rezkProof (x h : Expr) := Mixed.product 0 x rezk h fixed
def onTriangle (h : Expr) := after Triangle.shape (h.wk 0) (.var 0)
def innerProof (x h : Expr) :=
  LocalSelection.assemble 0 (Triangle.shape.fn x) (.two .app Triangle.hornTest (onTriangle h))
    (.two .app Triangle.propProof (onTriangle h))

section
variable (hx : Judges Γ x (.univ 1)) (hh : Judges Γ h (x.fn U))
include hx hh

theorem pointUnique : Judges Γ (pointProof x h) (Test.prop (pointSimp x h)) :=
  Mixed.productTyped hx (simplicialTyped _) hh (simProp Γ)

theorem rezkUnique : Judges Γ (rezkProof x h) (Test.prop (pointRezk x h)) :=
  Mixed.productTyped hx (rezkTyped _) hh (rezkProp Γ)

theorem innerUnique : Judges Γ (innerProof x h) (Test.prop (Triangle.inner x h)) := by
  have z := Judges.here (Γ:=Γ) (a:=Triangle.shape.fn x)
  rw [wk_fn,Expr.closed_wk _ 0 (Triangle.shapeTyped .empty).scope] at z
  have d := (Triangle.shapeTyped _).after (hh.wkFn _) z
  exact LocalSelection.assembleTyped ((Triangle.shapeTyped _).fn hx)
    ((Triangle.hornTestTyped _).applyFn d) (Test.pointAt (Triangle.hornProp _) d)

def restProof (x h u : Expr) :=
  pairProof (Triangle.inner x h) (coherent x h) (innerProof x h) u

def dataProof (x h u : Expr) :=
  pairProof (pointRezk x h) (Triangle.geometry x h) (rezkProof x h) (restProof x h u)

def totalProof (x h u : Expr) :=
  pairProof (pointSimp x h) (Triangle.dataOf x h) (pointProof x h) (dataProof x h u)

theorem conditionsUnique (hu : Judges Γ u (Test.prop (coherent x h))) :
    Judges Γ (totalProof x h u) (Test.prop (Triangle.conditions x h)) := by
  have c := pairProofTyped (Triangle.innerTyped hx hh) (coherentTyped hx hh) (innerUnique hx hh) hu
  have r := pairProofTyped (pointRezkTyped hx hh) (Triangle.geometryTyped hx hh)
    (rezkUnique hx hh) c
  exact pairProofTyped (pointSimpTyped hx hh) (Triangle.dataTyped hx hh) (pointUnique hx hh) r

end
end RSTT.FlatParameters.SubtypeTest
