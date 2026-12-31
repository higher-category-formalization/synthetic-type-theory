import FlatParameters.TriangleAssemblyPair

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
variable {i j o z : Expr}

open RelativeGluing (sub_Product)
open Triangle39 (sub_pull)
open Diagram38 (sub_args)
theorem sub_bottom (s : Sub) (x a w : Expr) :
    sub s (bottom x a w) = bottom (sub s x) (sub s a) (sub s w) := by
  simp only [bottom,low,Glue36.Applied.source,sub_args,sub_Product,sub_pull]
theorem sub_diagonal (s : Sub) (x a w : Expr) :
    sub s (diagonal x a w) = diagonal (sub s x) (sub s a) (sub s w) := by
  simp only [diagonal,GlueSquares.through,Glue36.Applied.alpha,sub_args,sub_Product,sub_pull]
theorem sub_step (s : Sub) (x a w v g : Expr) :
    sub s (step x a w v g) = step (sub s x) (sub s a) (sub s w) (sub s v) (sub s g) := by
  simp only [step,IteratedGlue.sub_bridge,A₀,A₁,F,low,high,GlueSquares.through,Glue36.Applied.alpha,
    Glue36.Applied.source,Glue36.Applied.dest,sub_args,sub_bottom]
theorem sub_H (s : Sub) (x a w v : Expr) :
    sub s (H x a w v) = H (sub s x) (sub s a) (sub s w) (sub s v) := by
  simp only [H,Glue36.Applied.map,lower,sub_args,sub_bottom]

def requirement (x a w v g k u i : Expr) :=
  atValue (bottom x a w) (diagonal x a w) (step x a w v g) (H x a w v) k
    (.pack (Product x) u i)

theorem byComponents (hx : Judges Γ x (.univ 1)) (ha : Judges Γ a ((base x).fn (.univ 0)))
    (hw : Judges Γ w (coherent (Triangle39.square x) (pull x a)))
    (hv : Judges Γ v (coherent (Product x) (bottom x a w)))
    (hc : Judges Γ c (x.fn (.univ 0))) (hg : Judges Γ g (Map x (A₁ x a w v) c))
    (hk : Judges Γ k (Map (Product x) (top x a w) (pulled x c)))
    (hp : ∃ p, Judges (Γ.bind (Product x)) p
      (requirement (x.wk 0) (a.wk 0) (w.wk 0) (v.wk 0) (g.wk 0) (k.wk 0)
        (.one .fst (.var 0)) (.one .snd (.var 0)))) :
    ∃ p, Judges Γ p (agreement x a w v g k) := by
  have a' := axes hx ha hw
  have h := (row hx ha hw hv).2.2.2.2
  have m := (forms hx ha hw hv hc hg).1
  apply onPairs hx a'.1 (pulledTyped hx hc) a'.2.2 m h hk
  simpa only [requirement,repack,wk_subst,sub_bottom,sub_diagonal,sub_step,sub_H] using hp

end RSTT.FlatParameters.Derivation.TriangleAssembly
