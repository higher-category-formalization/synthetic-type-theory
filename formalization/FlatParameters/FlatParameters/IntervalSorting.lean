import FlatParameters.SortedTriangle
import FlatParameters.Closed

/-! Instantiate the propositional retraction with the actual Axiom 2
terms. The square is curried, in the same order as the double power. -/
namespace RSTT.FlatParameters.Triangle
open TT Derivation Derivation.Sorting
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

def I := Expr.basic .interval
def shape := TT.simplex 0
def specialize (f : Expr) :=
  let p := evaluate (.two .app f I) (.basic .meet) (.basic .join)
  evaluate (evaluate (evaluate p (.basic .orderUnique) (.basic .meetComm))
    (.basic .joinComm) (.basic .meetAssoc)) (.basic .meetAbsorb) (.basic .joinAbsorb)
def ordering := specialize (shift 0 (sortTerm 0).read)
def retraction := specialize (shift 0 proof.read)
def first (t : Expr) := Expr.one .fst t
def second (t : Expr) := Expr.one .fst (.one .snd t)
def sortAt (t : Expr) := evaluate ordering (first t) (second t)

theorem orderingTyped (Γ : Env) : Judges Γ ordering (I.fn (I.fn shape)) := by
  have v := (sortTyped.closed 0 Γ).app (.basic .interval)
  have a := (v.app (.basic .meet)).app (.basic .join)
  have b := (a.app (.basic .orderUnique)).app (.basic .meetComm)
  have c := (b.app (.basic .joinComm)).app (.basic .meetAssoc)
  exact (c.app (.basic .meetAbsorb)).app (.basic .joinAbsorb)

def symbol (c : Basic) : Script := fun _ => .basic c
def canonical := (Sorting.sort 0 (symbol .interval) (symbol .meet) (symbol .join)
    (symbol .joinComm) (symbol .meetAssoc) (symbol .meetAbsorb)).read

theorem orderingBeta : Conv ordering canonical := by
  exact ((conversion ordering canonical 36).get (by decide +kernel)).down

theorem canonicalPath (Γ : Env) :
    Judges Γ retraction (.bind .pi shape (.two .ident (.var 0) (evaluate canonical
      (first (.var 0)) (second (.var 0))))) := by
  have v := (proofTyped.closed 0 Γ).app (.basic .interval)
  have a := (v.app (.basic .meet)).app (.basic .join)
  have b := (a.app (.basic .orderUnique)).app (.basic .meetComm)
  have c := (b.app (.basic .joinComm)).app (.basic .meetAssoc)
  exact (c.app (.basic .meetAbsorb)).app (.basic .joinAbsorb)

theorem shapeTyped (Γ : Env) : Judges Γ shape (.univ 0) :=
  closed (TT.checked 35 rfl) Γ

theorem sortAtTyped {Γ : Env} {t : Expr} (ht : Judges Γ t shape) :
    Judges Γ (sortAt t) shape := by
  have l : Judges Γ (first t) I := .fst ht
  have r : Judges Γ (second t) I := .fst (.snd ht)
  exact ((orderingTyped Γ).applyFn l).applyFn r

theorem retractionTyped (Γ : Env) :
    Judges Γ retraction (.bind .pi shape (.two .ident (.var 0) (sortAt (.var 0)))) := by
  have a := shapeTyped Γ
  have z : Judges (Γ.bind shape) (.var 0) shape := by
    simpa only [Expr.closed_wk shape 0 (shapeTyped .empty).scope] using
      (Judges.here (Γ:=Γ) (a:=shape))
  exact (canonicalPath Γ).conv (.pi a (.ident (shapeTyped _) z (sortAtTyped z)))
    (.bind (.refl _) (.two (.refl _) (.two (.two orderingBeta.symm (.refl _)) (.refl _))))

end RSTT.FlatParameters.Triangle
