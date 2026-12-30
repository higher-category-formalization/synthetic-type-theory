import FlatParameters.StructuralProperties

/-! The family over pairs of labels. Both labels live over the very
same type. Classification applied to the first section supplies all
the hypotheses about this family, with no uniqueness assumption. -/
namespace RSTT.FlatParameters.SubtypeTest
open TT Derivation Categories
set_option maxRecDepth 22000
set_option maxHeartbeats 2100000

open LICS.Mode
variable {Γ : Env} {u : Expr}

def pairs := Test.space U fields
def family := Test.index U fields

theorem pairsTyped (Γ : Env) : Judges Γ pairs (.univ 1) :=
  Test.spaceTyped (.typeU 0) (fieldsTyped Γ)

theorem familyTyped (Γ : Env) : Judges Γ family (pairs.fn U) :=
  Test.indexTyped (.typeU 0) (fieldsTyped Γ)

def readPair := Expr.one .out (.two .app (.one .fst (fourProof pairs family))
  (.one .introFlat (Test.first U fields)))

theorem readTyped (Γ : Env) : Judges Γ readPair (four pairs family) := by
  have t := fourCompared (pairsTyped (Γ.lock flat)) (familyTyped _)
  exact .out ((Judges.fst t).applyFn (.introFlat (Test.firstTyped (.typeU 0) (fieldsTyped _))))

def evidence := Expr.two .app (.one .fst (Triangle.upgrade pairs family)) readPair
theorem evidenceTyped (Γ : Env) : Judges Γ evidence (Triangle.conditions pairs family) :=
  (Judges.fst (Triangle.upgradeTyped (pairsTyped Γ) (familyTyped Γ))).applyFn (readTyped Γ)

theorem simplicialFibers (Γ : Env) : Judges Γ (.one .fst evidence) (pointSimp pairs family) :=
  .fst (evidenceTyped Γ)
theorem rezkFibers (Γ : Env) :
    Judges Γ (.one .fst (.one .snd evidence)) (pointRezk pairs family) :=
  .fst (tailTyped (evidenceTyped Γ))
theorem innerFamily (Γ : Env) :
    Judges Γ (.one .fst (.one .snd (.one .snd evidence))) (Triangle.inner pairs family) :=
  .fst (tailTyped (tailTyped (evidenceTyped Γ)))
theorem coherentFamily (Γ : Env) :
    Judges Γ (.one .snd (.one .snd (.one .snd evidence))) (coherent pairs family) :=
  tailTyped (tailTyped (tailTyped (evidenceTyped Γ)))

end RSTT.FlatParameters.SubtypeTest
