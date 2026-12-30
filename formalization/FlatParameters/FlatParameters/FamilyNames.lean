import FlatParameters.FamilyPost
import FlatParameters.LocalPropositions

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 33000
set_option maxHeartbeats 8900000

namespace FamilyPaths
open TotalContraction
open RelativeGluing (Map sub_Map)
open GlueLift (arrows applyGraph atBase atTarget)




open Detection (embedding embeddingTyped)
open Categories (fields codeConversion projectConversion categoryTyped objectsTyped names)
def objectProof :=
  Detection.projectionEmbedding 1 1 (.univ 0) fields (SubtypeTest.uniqueLabels Realization.labels)
theorem objectEmbedding (Γ : Env) : Judges Γ objectProof (embedding TT.cat (.univ 0) TT.objects) := by
  have u := Detection.projectionEmbeddingTyped (.typeU 0) (Categories.fieldsTyped Γ)
    (SubtypeTest.labelsTyped (Realization.labelsTyped Γ))
  refine u.conv (embeddingTyped (categoryTyped Γ) (.typeU 0) (objectsTyped Γ)) ?_
  have e := convFeed codeConversion projectConversion (embedding (.var 1) (.univ 0) (.var 0))
  simp only [Detection.sub_embedding,sub,feed1,feed0] at e
  exact e

variable {Γ : Env} {x a b f u h : Expr} {n : Nat}
def forgetEmb (n : Nat) (x : Expr) := applyPower n x TT.cat (.univ 0) TT.objects objectProof
def unique (n : Nat) (x a : Expr) := Expr.two .app (forgetEmb n x) a

theorem uniqueTyped (hn : n ≤ 1) (hx : Judges Γ x (.univ n))
    (ha : Judges Γ a (x.fn (.univ 0))) : Judges Γ (unique n x a) (Test.prop (names x a)) :=
  Detection.unique (postEmbedding hn hx (categoryTyped Γ) (.typeU 0)
    (objectsTyped Γ) (objectEmbedding Γ)) ha

theorem paths (hn : n ≤ 1) (hx : Judges Γ x (.univ n))
    (ha : Judges Γ a (x.fn (.univ 0))) (hb : Judges Γ b (x.fn (.univ 0)))
    (hf : Judges Γ f (Map x a b)) (hu : Judges Γ u (onTotal x a b f)) :
    ∃ k, Judges Γ k (.two .ident a b) := by
  have q : Judges Γ (term n) (arrows n ((onTotal (.var 3) (.var 2) (.var 1) (.var 0)).fn
    (.two .ident (.var 2) (.var 1)))) := typed Γ n hn
  have t := applyGraph q hx ha hb hf
  simp only [sub_fn,onTotal,sub_invertible,Display.sub_total,sub_projection,sub,
    atBase,GlueLift.atSource,atTarget,GlueLift.atMap] at t
  exact ⟨_,t.applyFn hu⟩

end FamilyPaths
end RSTT.FlatParameters.Derivation
