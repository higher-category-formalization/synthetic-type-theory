import FlatParameters.DisplayPaths
import FlatParameters.RhoSource

/-! Comparison of a displayed type with a literal pullback over any incoming map, including all base identification paths. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT Script Sorting
set_option maxRecDepth 24000
set_option maxHeartbeats 4300000

namespace Pullback

def over (x p y : Script) := fiberT (full x p) (Script.projection x p) y
def includeAt (x p y u : Script) := pair (over x p y) (pair (full x p) y u) (refl y)
def retrieve (x p y z : Script) :=
  Derivation.transport 0 x p (app (Script.projection x p) (fst z)) (snd (fst z)) y (snd z)
def identityType (n : Nat) := piT (U n) fun x => piT (arr x (U 0)) fun p =>
  piT x fun y => piT (over x p y) fun z => path (includeAt x p y (retrieve x p y z)) z
def identity (n : Nat) := lam (U n) fun x => lam (arr x (U 0)) fun p =>
  lam x fun y => lam (over x p y) fun z =>
  fun k => embed (Display.embedGet n 0 (x k).raw (p k).raw (y k).raw (z k).raw)
theorem identityTyped (Γ : Env) (n : Nat) : Judges Γ (identity n).read (identityType n).read := by
  let Δ := (Γ.bind (.univ n)).bind ((Expr.var 0).fn (.univ 0))
  have x : Judges Δ (.var 1) (.univ n) := Judges.here.wk _
  have p : Judges Δ (.var 0) ((Expr.var 1).fn (.univ 0)) := Judges.here
  have y : Judges (Δ.bind (.var 1)) (.var 0) (.var 2) := Judges.here
  have b := Display.overTyped (x.wk (.var 1)) (p.wkFn (.var 1)) y
  let d := Display.over (.var 2) (.var 1) (.var 0)
  have z : Judges ((Δ.bind (.var 1)).bind d) (.var 0) (Display.over (.var 3) (.var 2) (.var 1)) :=
    Judges.here
  have w := Display.embedGetTyped ((x.wk (.var 1)).wk d) ((p.wkFn (.var 1)).wkFn d) (y.wk d) z
  simp only [identity,Script.lam,Script.binder,Script.read,Code.raw,raw_embed]
  exact .lam (.typeU n) (.lam (Judges.fn Judges.here (.typeU 0)) (.lam x (.lam b w)))

end Pullback
end RSTT.FlatParameters.Derivation.Promotion.Rho
