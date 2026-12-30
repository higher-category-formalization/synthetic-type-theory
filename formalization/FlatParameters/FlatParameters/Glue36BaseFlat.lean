import FlatParameters.Glue36BaseSub

/-! Apply the comparison at the flat points of a family with coherent local lifts. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap family glued)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

namespace Applied
open RelativeGluing (Product Map sub_Product)
open Transpose (add)
open Open (context)
def family (x a : Expr) := add (add (fun _ => .univ 0) x) a
def args (x a w : Expr) := add (family x a) w

theorem coherent :
    Conv (Categories.coherent (Product (Open.x 2)) (Open.a 2))
      (Transport35.allLines Open.x Open.a 2) :=
  .bind (.refl _) (.trans (.two (.refl _) .beta) .beta)
theorem subCoherent (s : Sub) (x a : Expr) :
    sub s (Categories.coherent x a) = Categories.coherent (sub s x) (sub s a) := by
  simp only [Categories.coherent,Transpose.tested,Display.sub_sections,Transpose.sub_cubes,
    Transpose.sub_act,constSub s (Categories.liftsTyped .empty)]

variable {Γ : Env} {n : Nat} {x a w r t e : Expr}
theorem assigned (hx : Judges Γ x (.univ n)) (ha : Judges Γ a ((Product x).fn (.univ 0)))
    (hw : Judges Γ w (Categories.coherent (Product x) a)) :
    SubOK (context .empty n) Γ (args x a w) := by
  have f : SubOK (Open.second .empty n) Γ (family x a) := by
    unfold Open.second Open.first family
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact ha)
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact hx)
    intro i t ρ h
    cases h.1
  have c := coherent.subst (family x a)
  rw [subCoherent,sub_Product] at c
  have k := (Open.linesReady .empty n).replace f
  exact @Transpose.extend _ _ _ _ .plain _ f (hw.conv k c)

theorem forGlue (hn : n ≤ 1) (he : Judges Γ e (A4.four 0))
    (hx : Judges (Γ.lock .flat) x (.univ n))
    (ha : Judges (Γ.lock .flat) a ((Product x).fn (.univ 0)))
    (hw : Judges (Γ.lock .flat) w (Categories.coherent (Product x) a))
    (hr : Judges Γ r (Categories.pointRezk (Product x) a))
    (ht : Judges Γ t (Triangle.inner (Product x) a)) :
    ∃ k, Judges Γ k (TotalContraction.pointwise (Product x) a (B (args x a w)) (map (args x a w))) := by
  have s : SubOK (context .empty n) (Γ.lock .flat) (args x a w) := assigned hx ha hw
  have z := (zeroTyped s).fromLock
  have o := (((oneTyped s).fromLock).applyFn hr).applyFn ht
  exact A4.pointwiseOfEnds hn he hx ha (targetTyped s) (mapTyped s) z o

end Applied

end RSTT.FlatParameters.Derivation.Glue36
