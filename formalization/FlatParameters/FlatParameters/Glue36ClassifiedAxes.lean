import FlatParameters.Glue36ClassifiedTransport

/-! Reindex all four tests along the two endpoint inclusions. -/
namespace RSTT.FlatParameters.Derivation.Glue36.Applied
open TT
open RelativeGluing (Product Map Glue sub_Map sub_Product sub_Glue productTyped)
open GlueLift (Preserves)
open Transpose (add)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

def inclusion (j : Bool) := Expr.bind .lam (Open.x 3)
  (.pack (Product (Open.x 4)) (.var 0) (FlatParameters.Directed.endpoint j))
def row (j : Bool) := if j then Open.right 3 else Open.left 3
def atAxis (s : Sub) (j : Bool) := sub s (row j)

theorem embedTyped (j : Bool) :
    Judges (Open.context .empty 1) (inclusion j) ((Open.x 3).fn (Product (Open.x 3))) := by
  have h : Judges (Open.point .empty 1) (FlatParameters.Directed.endpoint j) (Form.I 4) := by
    cases j
    · exact .basic .lo
    · exact .basic .hi
  exact .lam (Open.xReady .empty 1) (.pack ((Open.baseSorted .empty 1).wk (Open.x 3)) .here h)

theorem axisTyped (j : Bool) :
    Judges (Open.context .empty 1) (row j) ((Open.x 3).fn (.univ 0)) := by
  cases j
  · exact Open.leftReady .empty 1
  · exact Open.rightReady .empty 1

theorem comparison (j : Bool) : Conv (row j) (after (Open.x 3) (Open.a 3) (inclusion j)) := by
  cases j <;> exact .symm (.bind (.refl _) (.two (.refl _) .beta))

variable {Γ : Env} {s : Sub} {u : Expr}
theorem atAxisTyped (hs : SubOK (Open.context .empty 1) Γ s) (j : Bool) :
    Judges Γ (atAxis s j) ((X s).fn (.univ 0)) := by
  have h := (axisTyped j).replace hs
  rw [sub_fn] at h
  exact h

theorem axisFour (hs : SubOK (Open.context .empty 1) Γ s)
    (hu : Judges Γ u (Categories.four (Product (X s)) (A s))) (j : Bool) :
    ∃ z, Judges Γ z (Categories.four (X s) (atAxis s j)) := by
  have v := (comparison j).subst s
  rw [sub_after] at v
  have p := (embedTyped j).replace hs
  rw [sub_fn,sub_Product] at p
  have h := baseTyped hs
  exact MarkedRows.reindexFour (productTyped h) h (familyTyped hs) p (atAxisTyped hs j) v hu
end RSTT.FlatParameters.Derivation.Glue36.Applied
