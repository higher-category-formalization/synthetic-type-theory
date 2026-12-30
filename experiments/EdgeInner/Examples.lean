import FlatParameters.EdgeInner

/-! Fix the zero section of the interval family over the simplex. -/
namespace RSTT.FlatParameters.Derivation.EdgeClient
open TT TT.Form
def family := lam TT.simplex fun _ => I
def sectionAtZero := lam TT.simplex fun _ => lo
def fixed := lam TT.simplex fun z => MarkDistribution.mark
  (eq (fst (snd z)) lo) (app family z) (app sectionAtZero z)

example (Γ : Env) :
    Judges Γ (evaluate EdgeComposition.rightOp (family 0) (sectionAtZero 0))
      (arr (RelativeGluing.orth TT.horn TT.simplex TT.incl family)
        (RelativeGluing.orth I TT.simplex TT.edge12 fixed) 0) := by
  have j := Triangle.shapeTyped Γ
  have p := Judges.lam j (Judges.basic .interval)
  have z : Judges Γ (sectionAtZero 0) (RelativeGluing.rows TT.simplex family 0) :=
    (Judges.lam j (Judges.basic .lo)).conv
      (.pi j (Display.evalTyped (a:=TT.simplex 0) (j:=0) (p:=family 0) p))
      (.bind (.refl _) (.symm .beta))
  exact ((EdgeComposition.rightTyped Γ).app p).app z

end RSTT.FlatParameters.Derivation.EdgeClient
