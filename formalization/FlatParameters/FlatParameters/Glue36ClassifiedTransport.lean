import FlatParameters.Glue36ClassifiedAssignment

/-! The transport chosen in Lemma 35 is the map appearing in the gluing family. -/
namespace RSTT.FlatParameters.Derivation.Glue36.Applied
open TT
open RelativeGluing (Product Map Glue sub_Map sub_Product sub_Glue productTyped)
open GlueLift (Preserves)
open Transpose (add)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

def source (s : Sub) := sub s (Open.left 3)
def dest (s : Sub) := sub s (Open.right 3)
def alpha (s : Sub) := sub s (Open.α 3)
def restrict : Sub := args (.var 4) (.var 3) (.var 0)

theorem compose (x a r v w t : Expr) :
    sub (stage x a r v w) (sub restrict t) = sub (args x a w) t := by
  rw [sub_sub]
  apply congrArg (fun q => sub q t)
  funext i
  match i with
  | 0 | 1 | 2 | _+3 => rfl

theorem bundle_eq (s : Sub) : B s = Glue (X s) (source s) (dest s) (alpha s) := by
  have q : Open.target 3 = Glue (Open.x 3) (Open.left 3) (Open.right 3) (Open.α 3) := rfl
  unfold B
  rw [q, sub_Glue]
  rfl

variable {Γ : Env} {x a r v w : Expr}
theorem outgoing (hx : Judges Γ x (.univ 1))
    (ha : Judges Γ a ((Product x).fn (.univ 0)))
    (hr : Judges Γ r (Categories.pointRezk (Product x) a))
    (hv : Judges Γ v (Triangle.inner (Product x) a))
    (hw : Judges Γ w (Categories.coherent (Product x) a)) :
    let s := args x a w
    ∃ p, Judges Γ p (Preserves x (source s) (dest s) (alpha s)) := by
  have k : Judges (Transport35.Product.stage .empty 1) (Transport35.picked 1)
      (Preserves (.var 4) (source restrict) (dest restrict) (alpha restrict)) :=
    Transport35.onChosen .empty 1 (.inr rfl)
  have t := k.replace (assignStage hx ha hr hv hw)
  rw [subPreserves,source,dest,alpha,compose,compose,compose] at t
  exact ⟨_,t⟩

theorem alphaTyped {s : Sub} (hs : SubOK (Open.context .empty 1) Γ s) :
    Judges Γ (alpha s) (Map (X s) (source s) (dest s)) := by
  have q : Judges (Open.context .empty 1) (Open.α 3)
      (Map (Open.x 3) (Open.left 3) (Open.right 3)) := Open.αReady .empty 1
  have t := q.replace hs
  rw [sub_Map] at t
  exact t

end RSTT.FlatParameters.Derivation.Glue36.Applied
