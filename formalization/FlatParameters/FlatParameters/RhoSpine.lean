import FlatParameters.RhoCodeAtArrow

/-! Check large conversion diagrams by reducing along the elimination spine and comparing fields on demand. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Outer.Ordinary

namespace Seam

open Squares (X A stage)
open Pullback.Standard (frame res)
open Literal (H Δ)

namespace Reinsert
open Pullback.Standard (displayed displayedTotal forget forgetEdge)

namespace Square
open Family (arrows)

namespace Compute
abbrev Compare := (x y : Expr) → Option (PLift (Conv x y))

def reduceOne (checkMore : Compare) : (x : Expr) → Option (Step x)
| .two .app (.bind .lam _ x) y =>
  some ⟨sub (replaceAt 0 y) x, by rw [sub_replace]; exact .beta⟩
| .one .fst (.pack _ _ _) => some ⟨_,.fst⟩
| .one .snd (.pack _ _ _) => some ⟨_,.snd⟩
| .two .ap _ (.one .refl _) => some ⟨_,.apRefl⟩
| .two .app (.two .app (.two .app (.two .app (.two (.ind _) _ x) _) _) y) (.one .refl z) => do
  let a ← checkMore y x
  let b ← checkMore z x
  return ⟨_,.trans (.two (.two (.refl _) a.down) (.one b.down)) .ind⟩
| .two .app (.two .app (.two .app (.two .app (.two (.ind _) _ _) _) _) _) e => do
  let h ← reduceOne checkMore e
  return ⟨_,.two (.refl _) h.property⟩
| .two .app f _ => do
  let h ← reduceOne checkMore f
  return ⟨_,.two h.property (.refl _)⟩
| .two .ap _ e => do
  let h ← reduceOne checkMore e
  return ⟨_,.two (.refl _) h.property⟩
| .one .fst z => do
  let h ← reduceOne checkMore z
  return ⟨_,.one h.property⟩
| .one .snd z => do
  let h ← reduceOne checkMore z
  return ⟨_,.one h.property⟩
| _ => none

def branches (checkMore : Compare) : Compare
| .two op x y, .two op' x' y' => do
  if h : op = op' then
    let a ← checkMore x x'
    let b ← checkMore y y'
    return ⟨by subst op'; exact .two a.down b.down⟩
  else none
| .one op x, .one op' x' => do
  if h : op = op' then
    let a ← checkMore x x'
    return ⟨by subst op'; exact .one a.down⟩
  else none
| .bind op x y, .bind op' x' y' => do
  if h : op = op' then
    let a ← checkMore x x'
    let b ← checkMore y y'
    return ⟨by subst op'; exact .bind a.down b.down⟩
  else none
| .pack t x y, .pack t' x' y' => do
  let a ← checkMore t t'
  let b ← checkMore x x'
  let c ← checkMore y y'
  return ⟨.pack a.down b.down c.down⟩
| _,_ => none

def run : Nat → Compare
| 0 => fun _ _ => none
| n+1 => fun x y => do
  if h : x = y then return ⟨by subst y; exact .refl _⟩
  let checkMore := run n
  if let some l := reduceOne checkMore x then
    let e ← checkMore l.val y
    return ⟨.trans l.property e.down⟩
  if let some r := reduceOne checkMore y then
    let e ← checkMore x r.val
    return ⟨.trans e.down (.symm r.property)⟩
  branches checkMore x y
end Compute
end Square
end Reinsert
end Seam
end Outer.Ordinary
end RSTT.FlatParameters.Derivation.Promotion.Rho
