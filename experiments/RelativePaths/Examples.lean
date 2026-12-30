import FlatParameters.RelativeGluePaths

/-! Use the restriction theorem in a locked context and apply it
to both endpoints of a loop on a dependent section. -/
namespace RSTT.FlatParameters.Derivation.PathClient
open TT TT.Form Disjunction

def sections (b t : Form) := all b (app t)
def along (a j t : Form) := lam a fun i => app t (app j i)
def loopType := all (U 0) fun a => all (U 0) fun b => all (arr a b) fun j =>
  all (arr b (U 0)) fun t =>
  let s := sections b t
  arr (isEquiv s (sections a (along a j t)) (lam s (along a j)))
    (all s fun f =>
      let w := along a j f
      isEquiv (Relative.links b f f) (Relative.links a w w)
        (lam (Relative.links b f f) (along a j)))

open Script Sorting
open Limits (rows)
open RelativeGluing (onPaths pathsTyped)
set_option maxRecDepth 18000
set_option maxHeartbeats 3600000

def loopBody := Script.lam (RelativeGluing.pathType 0) fun r =>
  PathRestriction.params 0 Script.lam fun a b j t e =>
    Script.lam (rows b t) fun f => bin (Script.app (bin (bin r a b) j t) e) f f
def target := PathRestriction.params 0 piT fun a b j t _ =>
  piT (rows b t) fun f => eqv (hom b f f) (Limits.edge a j f f) (Limits.restrict a b j f f)
def goal := Script.arr (RelativeGluing.pathType 0) target

theorem loopTyped : Every .empty loopBody.read goal.read :=
  verified (t := loopBody) (a := goal) 80 (by unfold derivable; decide +kernel)

example (Γ : Env) : Judges (Γ.lock LICS.Mode.flat)
    (.two .app (shift 0 loopBody.read) onPaths) (loopType 0) := by
  have h : Judges (Γ.lock LICS.Mode.flat) (shift 0 loopBody.read)
      ((RelativeGluing.pathType 0).read.fn (loopType 0)) := loopTyped.closed 0 _
  exact h.applyFn (pathsTyped _)

end RSTT.FlatParameters.Derivation.PathClient
