import FlatParameters.HornOpen
import FlatParameters.InnerTriangle

/-! Pull the displayed inner restriction back to a constant triangle.
This gives precisely the Segal hypothesis for Horn.extendTyped. -/
namespace RSTT.FlatParameters.Triangle
open TT Derivation
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
variable {Γ : Env} {a b x h v s t p : Expr}

def constant (b : Expr) := Expr.bind .lam shape (b.wk 0)
def atConstant (v b : Expr) := Expr.two .app v (constant b)
def restrictionAt (h b : Expr) := Expr.two .app hornTest (after shape h (constant b))

theorem sub_constant (r : Sub) (b : Expr) :
    sub r (constant b) = constant (sub r b) := by
  simp only [constant,sub,sub_shape,sub_wk]

theorem sub_atConstant (r : Sub) (v b : Expr) :
    sub r (atConstant v b) = atConstant (sub r v) (sub r b) := by
  simp only [atConstant,sub,sub_constant]

theorem fiberBeta : Conv (restrictionAt (.var 1) (.var 0))
    (Horn.segalType (.two .app (.var 1) (.var 0))) :=
  ((conversion _ _ 65).get (by decide +kernel)).down

theorem atConstantBeta (h b : Expr) :
    Conv (restrictionAt h b) (Horn.segalType (.two .app h b)) := by
  let r := Test.args (.univ 0) h b
  have u := fiberBeta.subst r
  simp only [restrictionAt,sub,sub_after,sub_constant,sub_shape,
    constSub _ (hornTestTyped .empty), Horn.sub_segalType] at u
  exact u

theorem segalTyped (ha : Judges Γ a U) : Judges Γ (Horn.segalType a) U := by
  have k : Judges (Γ.bind U) (Horn.segalType (.var 0)) U :=
    ofOld (g:=[U]) (TT.checked 88 rfl) (Extends.empty.bind _)
  have l := k.inst ha
  rw [← sub_replace,Horn.sub_segalType] at l
  exact l

theorem fiberSegal (hh : Judges Γ h (x.fn U))
    (hv : Judges Γ v (inner x h)) (hb : Judges Γ b x) :
    Judges Γ (atConstant v b) (Horn.segalType (.two .app h b)) := by
  have k : Judges Γ (constant b) (shape.fn x) := .lam (shapeTyped Γ) (hb.wk _)
  have z := hv.app k
  rw [← sub_replace,sub,sub_after,sub_shape,sub_replace,Expr.sub_wk,sub_replace,Expr.sub_wk] at z
  exact z.conv (segalTyped (hh.applyFn hb)) (atConstantBeta h b)

theorem universalSegal (hb : Judges Γ b TT.cat) :
    Judges Γ (atConstant universal b) (Horn.segalType (.two .app TT.objects b)) :=
  fiberSegal (Categories.objectsTyped Γ) (universalTyped Γ) hb

end RSTT.FlatParameters.Triangle
