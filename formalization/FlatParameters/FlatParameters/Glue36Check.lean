import FlatParameters.RhoSpine
import FlatParameters.Glue36Lines

/-! Check application boundaries on demand. When normalizing the goal completely is costly, compare the elimination spines only as far as they differ. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (rows arrow product familyMap)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 32000
set_option maxHeartbeats 2300000
set_option pp.maxSteps 1200

namespace RowCheck
open Promotion.Rho.Outer.Ordinary.Seam.Reinsert.Square.Compute (run)
def compare (f : Engine) (s : Scope) (t : Code) (a : Expr) :
    Option (PLift (Every s.env t.raw a)) := do
  let some ⟨b,h⟩ := f s t | none
  if e : b = a then return ⟨e ▸ h⟩
  let some ⟨p⟩ := run 130 b a | none
  let some ⟨_,k⟩ := sortOf f s a | none
  return ⟨h.conv k p⟩
def apply (f : Engine) (s : Scope) (t : Code) : Answer s t :=
  match t with
  | .two .app x y => do
    let some ⟨.bind .pi a _,h⟩ := f s x | secondOrder f s x y .app
    let some ⟨k⟩ := compare f s y a | none
    return ⟨_,.app h k⟩
  | u => enriched f s u
def infer : Nat → Engine
| 0 => fun _ _ => none
| n+1 => apply (infer n)
def valid (t a : Expr) := (compare (infer 120) .empty (embed t) a).isSome
theorem checked {t a : Expr} (h : valid t a) : Every .empty t a := by
  have k := ((compare (infer 120) .empty (embed t) a).get h).down
  rw [raw_embed] at k
  exact k
end RowCheck

end RSTT.FlatParameters.Derivation.Glue36
