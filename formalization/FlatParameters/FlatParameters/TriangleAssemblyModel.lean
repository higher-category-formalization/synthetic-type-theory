import FlatParameters.TriangleAssemblyAxes

namespace RSTT.FlatParameters.Derivation.TriangleAssembly
open TT
set_option maxRecDepth 35000
set_option maxHeartbeats 5900000
set_option pp.maxSteps 1000

open RelativeGluing (Map Product Glue productTyped glueTyped)
open Triangle39 (base square pull back baseTyped squareTyped pullTyped backTyped)
open GlueSquares (low high through output maps)
open Glue36.Applied (atAxisTyped alphaTyped choices choicesTyped)
open Categories (four coherent)
open GlueLift (Preserves)
open MarkedRows (pulled pulledTyped)
open TotalContraction (onTotal Detects)
open GluingHorn.LocalCut (localUnary)
variable {Γ : Env} {x a b c d f g h k l m n p r t u v w y e : Expr}

theorem row (hx : Judges Γ x (.univ 1)) (ha : Judges Γ a ((base x).fn (.univ 0)))
    (hw : Judges Γ w (coherent (Triangle39.square x) (pull x a)))
    (hv : Judges Γ v (coherent (Product x) (bottom x a w))) :
    Judges Γ (A₀ x a w v) (x.fn (.univ 0)) ∧
    Judges Γ (A₁ x a w v) (x.fn (.univ 0)) ∧
    Judges Γ (F x a w v) (Map x (A₀ x a w v) (A₁ x a w v)) ∧
    Judges Γ (B₀ x a w v) ((Product x).fn (.univ 0)) ∧
    Judges Γ (H x a w v) (Map (Product x) (bottom x a w) (B₀ x a w v)) := by
  have q : SubOK (Glue36.Open.context .empty 1) Γ (lower x a w v) :=
    Glue36.Applied.assigned hx (axes hx ha hw).1 hv
  rw [← outputEq]
  exact ⟨atAxisTyped q false,atAxisTyped q true,alphaTyped q,
    Glue36.Applied.targetTyped q,Glue36.Applied.mapTyped q⟩

theorem forms (hx : Judges Γ x (.univ 1)) (ha : Judges Γ a ((base x).fn (.univ 0)))
    (hw : Judges Γ w (coherent (Triangle39.square x) (pull x a)))
    (hv : Judges Γ v (coherent (Product x) (bottom x a w)))
    (hc : Judges Γ c (x.fn (.univ 0))) (hg : Judges Γ g (Map x (A₁ x a w v) c)) :
    Judges Γ (step x a w v g) (Map (Product x) (B₀ x a w v) (pulled x c)) ∧
    Judges Γ (B₁ x a w v c g) ((Triangle39.square x).fn (.univ 0)) ∧
    Judges Γ (model x a w v c g) ((base x).fn (.univ 0)) := by
  obtain ⟨i,j,k,_⟩ := row hx ha hw hv
  have h := IteratedGlue.typed hx i j hc k hg
  exact ⟨IteratedGlue.bridgeTyped hx i j hc k hg,h,backTyped hx h⟩

theorem classify (hx : Judges Γ x (.univ 1)) (ha : Judges Γ a ((base x).fn (.univ 0)))
    (hw : Judges Γ w (coherent (Triangle39.square x) (pull x a)))
    (hv : Judges Γ v (coherent (Product x) (bottom x a w)))
    (hc : Judges Γ c (x.fn (.univ 0))) (hg : Judges Γ g (Map x (A₁ x a w v) c))
    (hl : Judges Γ l (localUnary 0)) (ht : Judges Γ t (four (Product x) (bottom x a w)))
    (hy : Judges Γ y (four x c)) (he : Judges Γ e (Preserves x (A₁ x a w v) c g)) :
    ∃ d, Judges Γ d (four (base x) (model x a w v c g)) := by
  have b := (axes hx ha hw).1
  have q : SubOK (Glue36.Open.context .empty 1) Γ (lower x a w v) :=
    Glue36.Applied.assigned hx b hv
  obtain ⟨i,j,k,_⟩ := row hx ha hw hv
  obtain ⟨_,s⟩ := Glue36.Applied.preservesTransport hx b ht hv
  obtain ⟨_,u₀⟩ := Glue36.Applied.axisFour q ht false
  obtain ⟨_,u₁⟩ := Glue36.Applied.axisFour q ht true
  exact IteratedGlue.restriction hl hx i j hc k hg u₀ u₁ hy s he
    (baseTyped hx) (Triangle39.restrictTyped hx)

end RSTT.FlatParameters.Derivation.TriangleAssembly
