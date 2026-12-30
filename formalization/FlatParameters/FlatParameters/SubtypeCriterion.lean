import FlatParameters.FlatConditions

/-! Reduction of LICS Lemma 32 to one explicit flat proposition.
The conclusion is about the original closed Σ code. -/
namespace RSTT.FlatParameters.SubtypeTest
open TT Derivation Categories
set_option maxRecDepth 22000
set_option maxHeartbeats 2100000

open LICS.Mode
variable {Γ : Env} {u x h : Expr}

def subobject := Expr.bind .pi U (Test.prop TT.catTest)
def comparison := Test.prop (.one .flat last)

theorem bodyTyped (Γ : Env) : Judges (Γ.bind U) TT.catTest (.univ 1) := by
  apply ofOld (g:=[U]) _ (Extends.empty.bind _)
  refine TT.Has.sigma (i:=0) (j:=1) TT.simDef ?_
  refine TT.Has.sigma (i:=0) (j:=1) TT.rezkDef ?_
  refine TT.Has.sigma (i:=1) (j:=1) ?_ ?_
  · exact TT.name_typed (.typeU 0) TT.innerOne (k:=2) (by intro r; exact .var rfl)
  · exact TT.name_typed (.typeU 0) TT.localDef (k:=3) (by intro r; exact .var rfl)

theorem comparisonTyped (Γ : Env) : Judges Γ comparison (.univ 1) :=
  Test.propTyped (.flat (coherentTyped (pairsTyped _) (familyTyped _)))

theorem subobjectTyped (Γ : Env) : Judges Γ subobject (.univ 1) :=
  .pi (.typeU 0) (Test.propTyped (bodyTyped Γ))

theorem toRaw : Conv (Test.pointwise U fields) subobject :=
  .bind (.refl _) (Test.propCongr fieldConversion)

theorem subtype (hu : Judges Γ u comparison) :
    Judges Γ (uniqueLabels u) subobject :=
  (labelsTyped hu).conv (subobjectTyped Γ) toRaw

def abstractProof := Expr.bind .lam comparison (uniqueLabels (.var 0))

theorem abstractTyped (Γ : Env) : Judges Γ abstractProof (comparison.fn subobject) := by
  have v := Judges.here (Γ:=Γ) (a:=comparison)
  rw [Expr.closed_wk _ 0 (comparisonTyped .empty).scope] at v
  unfold Expr.fn
  rw [Expr.closed_wk _ 0 (subobjectTyped .empty).scope]
  exact .lam (comparisonTyped Γ) (subtype v)

def nameProof (x h u : Expr) :=
  Test.pull 1 1 (names x h) (Categories.comparison x h)
    (Test.product 1 x fields h (uniqueLabels u))

theorem uniqueName (hx : Judges Γ x (.univ 1)) (hh : Judges Γ h (x.fn U))
    (hu : Judges Γ u comparison) :
    Judges Γ (nameProof x h u) (Test.prop (names x h)) :=
  Test.pullTyped (namesTyped hx hh) (witnessesTyped hx hh)
    (Categories.comparisonTyped hx hh) (Test.productTyped hx (fieldsTyped Γ) hh (labelsTyped hu))

def byPaths (u : Expr) :=
  uniqueLabels (Test.flatProof last (LocalSelection.coherentProof pairs family u))

theorem sufficient (hu : Judges (Γ.lock flat) u (LocalSelection.compareLines pairs family)) :
    Judges Γ (byPaths u) subobject :=
  subtype (Test.flatProp (coherentTyped (pairsTyped _) (familyTyped _))
    (LocalSelection.coherentProp (pairsTyped _) (familyTyped _) hu))

end RSTT.FlatParameters.SubtypeTest
