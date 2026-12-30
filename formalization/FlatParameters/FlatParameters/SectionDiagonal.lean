import FlatParameters.SectionUniform

namespace RSTT.FlatParameters.Derivation.SectionProduct
open TT TT.Form TT.Induction Disjunction Distribute
set_option maxRecDepth 36000
set_option maxHeartbeats 8200000

open Promotion.DiagramTest (P)
open RelativeGluing (orth arrow)
open FixedEdge (A Y)
def row (s : Form) := lam s fst
def locus (s b : Form) := lam s fun z => eq (fst (snd z)) b
def testAt (i b s j d x : Form) := orth i s j (marked s (row s) (locus s b) d x)
def onEdge := testAt I lo TT.simplex TT.diagonal A Y 2
def actualMark := two P A Y 2
def abstractTest := testAt Matching.model.i Matching.model.b Matching.model.source
  (Matching.diag Matching.model Matching.self) Matching.fam Matching.sec 8
def encode := ensure I TT.simplex TT.diagonal (row TT.simplex) (locus TT.simplex lo) P
def decode := recover I TT.simplex TT.diagonal (row TT.simplex) (locus TT.simplex lo) P
theorem rawTyped (Γ : Env) : Judges (Matching.env Γ) onEdge (.univ 0) :=
  Matching.checkedHere (x:=abstractTest) (t:=.univ 0) Γ (by unfold Matching.valid; decide +kernel)
theorem actualTyped (Γ : Env) : Judges (Matching.env Γ) actualMark (.univ 0) :=
  ((Promotion.DiagramTest.pTyped _).app (Matching.aVar Γ)).app (Matching.fVar Γ)
theorem encodeTyped (Γ : Env) : Judges Γ RelativeGluing.diagonalOp (encode 0) := by
  have h : Judges Γ (encode 0) (.univ 1) :=
    .pi (LocalSelection.edgeTyped Γ) (.pi (LocalSelection.sectionsTyped Γ) ((actualTyped Γ).fn (rawTyped Γ)))
  exact (RelativeGluing.diagonalRuleTyped Γ).conv h ((conversion _ _ 55).get (by decide +kernel)).down
theorem decodeTyped (Γ : Env) : Judges Γ RelativeGluing.localOp (decode 0) := by
  have h : Judges Γ (decode 0) (.univ 1) :=
    .pi (LocalSelection.edgeTyped Γ) (.pi (LocalSelection.sectionsTyped Γ) ((rawTyped Γ).fn (actualTyped Γ)))
  exact (RelativeGluing.localRuleTyped Γ).conv h ((conversion _ _ 55).get (by decide +kernel)).down

def lineOp := evaluate (evaluate (evaluate (evaluate uniformOp (I 0) (TT.simplex 0))
    (TT.diagonal 0) (row TT.simplex 0)) (locus TT.simplex lo 0) (P 0))
    RelativeGluing.diagonalOp RelativeGluing.localOp
theorem lineTyped (Γ : Env) : Judges Γ lineOp (productWith I P 0) := by
  have r := closed (x:=row TT.simplex 0) (a:=arr TT.simplex I 0) (TT.checked 95 rfl) Γ
  have w := closed (x:=locus TT.simplex lo 0) (a:=arrow TT.simplex 0) (TT.checked 95 rfl) Γ
  have j := closed (x:=TT.diagonal 0) (a:=arr I TT.simplex 0) (TT.checked 95 rfl) Γ
  have k := (((uniformTyped Γ).app (.basic .interval)).app (Triangle.shapeTyped Γ)).app j
  exact ((((k.app r).app w).app (Promotion.DiagramTest.pTyped Γ)).app (encodeTyped Γ)).app (decodeTyped Γ)

end RSTT.FlatParameters.Derivation.SectionProduct
