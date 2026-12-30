import FlatParameters.RelativeGlueInput
import FlatParameters.RelativeGluePaths

/-! The general relative path closure and the actual retraction of
the ordered triangle supply the last two structural inputs. -/
namespace RSTT.FlatParameters.Derivation.RelativeGluing
open TT TT.Form TT.Induction Disjunction
open GluingHorn (simpleCode hornCode xCoord yCoord)
set_option maxRecDepth 29000
set_option maxHeartbeats 5100000

theorem pathsBeta : Conv (pathType 0).read (relativePaths 0) := by
  iterate 7 apply Conv.bind (.refl _)
  refine Limits.byTop ?_ ?_ rfl rfl
  · exact .bind (.refl _) (.symm .beta)
  · exact .bind (.refl _) (.trans (.two .beta .beta) (.symm (.trans .beta .beta)))

theorem pathsSorted : Every .empty (relativePaths 0) (.univ 1) :=
  validate (by unfold accepts; decide +kernel)

theorem restrictions (Γ : Env) : Judges Γ onPaths (relativePaths 0) :=
  (pathsTyped Γ).conv (pathsSorted.closed 0 Γ) pathsBeta

def pull (v : Expr) := applied onPaths v
theorem pullTyped {Γ : Env} {v : Expr}
    (hv : Judges Γ v (GluingHorn.LocalCut.localUnary 0)) :
    Judges Γ (pull v) (resultAt 0) := appliedTyped (restrictions Γ) hv

def concrete (n : Nat) := innerRule n I TT.simplex lo simpleCode hornCode
def useAt (v : Expr) :=
  evaluate (evaluate (evaluate (evaluate v (I 0) (TT.simplex 0)) (lo 0) Triangle.row)
    Triangle.column Categories.simplicial) Triangle.hornTest Triangle.ordering
def instantiate (n : Nat) (v : Expr) :=
  evaluate (useAt (.two .app (innerBody n 0) extProof.read)) Triangle.retraction (pull v)

theorem unshift (a : Expr) : shift 0 a = a := by
  induction a with
  | two o x y ih jh => cases o <;> simp [shift,opAt,ih,jh]
  | _ => simp_all [shift]

theorem specialize {a b : Expr} (h : Every .empty a b) (Γ : Env) : Judges Γ a b := by
  have k := h.closed 0 Γ
  rw [unshift,unshift] at k
  exact k

theorem innerTyped {Γ : Env} {v : Expr} (n : Nat)
    (h : Every .empty (innerBody n 0) (innerArgs n 0))
    (hv : Judges Γ v (GluingHorn.LocalCut.localUnary 0)) :
    Judges Γ (instantiate n v) (concrete n 0) := by
  have t : Judges Γ (.two .app (innerBody n 0) extProof.read) (innerType n 0) :=
    (specialize h Γ).app (specialize GluingHorn.feTyped Γ)
  have a := ((t.app (.basic .interval)).app (Triangle.shapeTyped Γ)).app (.basic .lo)
  have b := ((a.app (Triangle.rowTyped Γ)).app (Triangle.columnTyped Γ)).app
    (Categories.simplicialTyped Γ)
  have c := (b.app (Triangle.hornTestTyped Γ)).app (Triangle.orderingTyped Γ)
  exact (c.app (Triangle.restrictedPath Γ)).app (pullTyped hv)

end RSTT.FlatParameters.Derivation.RelativeGluing
