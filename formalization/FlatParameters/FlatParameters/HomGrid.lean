import FlatParameters.HomSmallCodes

/-! Relative square extension with path codes in the small universe.
All large eliminations remain in the identity fragment. -/
namespace RSTT.FlatParameters.Derivation.HomLocality
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 36000
set_option maxHeartbeats 6400000
set_option pp.maxSteps 3000
namespace Grid
open Relative (bounded lowerLine upperLine cut isSet)

def simple := lam Relative.evaluatedType fun q =>
  grid 0 lam fun a b e d _ l r => six q a b e d l r
def goal (n : Nat) := grid n all fun a b e d _ l r =>
  arr (eq (app r b) (app l e)) (arr (isSet a) (bounded a b e d l r))
theorem simpleChecked : Every .empty (simple 0) (arr Relative.evaluatedType (goal 0) 0) :=
  validate (by unfold accepts; decide +kernel)

def result := grid 1 all fun a b e d k l r =>
  arr (coded a b e k l r) (bounded a b e d l r)
def decode := lam lowerAt fun u => lam upperAt fun v =>
  grid 1 lam fun a b e d k l r => lam (coded a b e k l r) fun z =>
    let h := lift a b e k z
    let get := fun w => two (six w a b e d k l) r z
    pair (bounded a b e d l r) h
      (pair (Form.prod (lowerLine a b e l h) (upperLine a b e r h)) (get u) (get v))
def decodeArgs := arr lowerAt (arr upperAt result)
theorem decodeChecked : Every .empty (decode 0) (decodeArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def decoder := evaluate (decode 0) (lower 0) (upper 0)
theorem decoderReady : Every .empty decoder (result 0) :=
  (decodeChecked.app lowerChecked).app upperChecked

def glued := lam givenAt fun u => lam result fun v =>
  grid 1 lam fun a b e d k l r => lam (eq (app r b) (app l e)) fun p =>
  lam (isSet a) fun s =>
    let get := fun w => app (six w a b e d k l) r
    app (get v) (two (get u) p s)
def inputs := arr givenAt (arr result (goal 1))
theorem gluedChecked : Every .empty (glued 0) (inputs 0) :=
  validate (by unfold accepts; decide +kernel)

def operation (n : Nat) := if n = 0 then Expr.two .app (simple 0) Relative.lineOp else
  evaluate (glued 0) giveOp decoder
theorem typed (Γ : Env) (n : Nat) (hn : n = 0 ∨ n = 1) :
    Judges Γ (operation n) (goal n 0) := by
  rcases hn with rfl | rfl
  · exact (simpleChecked.closed 0 Γ).app (Relative.lineTyped Γ)
  · have h : Judges Γ (glued 0) (inputs 0) := gluedChecked.closed 0 Γ
    exact (h.app (giveTyped Γ)).app (decoderReady.closed 0 Γ)

def trivial := lam (U 0) fun t => lam t fun x => lam t fun y =>
  let e := eq x y
  let q := lam e id
  pair (code e) e (pair (split e e) q (pair (backMap e e q) q (lam e refl)))
def automatic := all (U 0) smallPaths
theorem trivialChecked : Every .empty (trivial 0) (automatic 0) :=
  validate (by unfold accepts; decide +kernel)

end Grid
end RSTT.FlatParameters.Derivation.HomLocality
