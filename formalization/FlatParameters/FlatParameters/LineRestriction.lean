import FlatParameters.LineSquareCut

namespace RSTT.FlatParameters.Derivation.LineInduction
open TT TT.Form TT.Induction Disjunction
open SectionProduct (column product lifts sends eachColumn transformation mapRow liftAll)
open RelativeGluing (rows arrow familyMap graph)
open GluingHorn (mapTo)
open ProductLine (inputs output endMap acts passage compareRule bridge test)
set_option maxRecDepth 36000
set_option maxHeartbeats 8200000

open RelativeGluing (specialize)
open GluingHorn (segalCode)
open ProductLine (low lowTyped)

def squareCode := lam (arr I (arrow I)) TT.innerAt
theorem constantConv : Conv (constantSquare I squareCode 0) (segalCode 0) :=
  ((conversion _ _ 75).get (by decide +kernel)).down
theorem firstConv : Conv (firstSquare I squareCode 0) (low 0) :=
  ((conversion _ _ 75).get (by decide +kernel)).down

def cutOp (n : Nat) := evaluate (cut n 0) (I 0) Categories.square
theorem cutTyped (Γ : Env) (n : Nat) (hn : n ≤ 1) :
    Judges Γ (cutOp n) (slicing n I squareCode segalCode low 0) := by
  have e : n = 0 ∨ n = 1 := by omega
  have k : Every .empty (cut n 0) (cutType n 0) := by
    rcases e with rfl|rfl
    · exact cutTyped0
    · exact cutTyped1
  have h : Judges Γ (cutOp n)
      (slicing n I squareCode (constantSquare I squareCode) (firstSquare I squareCode) 0) :=
    ((specialize k Γ).app (.basic .interval)).app (Categories.squareTyped Γ)
  refine h.conv (i:=n+1) ?_ ?_
  · exact closed (TT.checked 155 (by rcases e with rfl|rfl <;> decide +kernel)) Γ
  · iterate 3 apply Conv.bind (.refl _)
    exact .bind (.bind (.refl _) (.two constantConv (.refl _)))
      (.bind (.refl _) (.two firstConv (.refl _)))

end RSTT.FlatParameters.Derivation.LineInduction
