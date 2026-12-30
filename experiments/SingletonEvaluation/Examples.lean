import FlatParameters.SingletonEvaluationFixed

namespace RSTT.FlatParameters.EvaluationExamples
open TT Derivation Diagram38
open Diagram38.Interval (X center xTyped)
open Diagram38.Projection (fixed fixedTyped)
open SingletonMap

variable {Γ : Env} {a b h : Expr}

-- The actual projection of the packaged equivalence evaluates a family map.
example (ha : Judges Γ a TT.cat) (hb : Judges Γ b TT.cat)
    (hh : Judges Γ h (maps a b)) :
    Judges Γ (.two .app (.one .fst (comparison a b)) h) (functors a b) ∧
      Conv (.two .app (.one .fst (comparison a b)) h) (.two .app h center) :=
  ⟨(comparisonTyped ha hb).fst.applyFn hh,evaluationBeta _ _ _⟩

theorem own (ha : Judges Γ a TT.cat) :
    ∃ k, Judges Γ k (Categories.names X (D (fixed a))) := by
  have hx := xTyped Γ
  have f := fixedTyped ha
  have t := DTyped f
  exact ⟨_,pairFiber (hx.fn (Categories.categoryTyped Γ)) (hx.fn (.typeU 0))
    (hx.post (Categories.categoryTyped Γ) (Categories.objectsTyped Γ)) t f (.refl t)⟩

-- Extend an arbitrary ordinary function and apply automatic preservation.
example (ha : Judges Γ a TT.cat) (hb : Judges Γ b TT.cat)
    (hh : Judges Γ h (functors a b)) :
    ∃ f k, Judges Γ f (maps a b) ∧
      Conv (.two .app (evaluation a b) f) h ∧
      Judges Γ k (GlueLift.Preserves X (D (fixed a)) (D (fixed b)) f) := by
  have p := DTyped (fixedTyped ha)
  have q := DTyped (fixedTyped hb)
  have t := hh.conv (functionsTyped p q) (fixedFunctions _ _).symm
  have u := (extendTyped p q).applyFn t
  obtain ⟨_,v⟩ := own ha
  obtain ⟨_,w⟩ := own hb
  obtain ⟨_,k⟩ := SingletonMap.named p q u v w
  exact ⟨_,_,u,evExtension _ _ _,k⟩
end RSTT.FlatParameters.EvaluationExamples
