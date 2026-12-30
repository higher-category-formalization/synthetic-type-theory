import FlatParameters.Glue36Climb
import FlatParameters.Transport35Square

/-! A local-edge predicate is invariant under reindexing a section by a pointwise equality of interval coordinates. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (rows arrow product familyMap)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 32000
set_option maxHeartbeats 2300000
set_option pp.maxSteps 1200

namespace Reindex
open GlueLift (mapType)
def paths (i y z : Form) := Relative.links i y z
def pulled (i a y : Form) := lam i fun j => two a j (app y j)
def overRow (i a y : Form) := rows i (pulled i a y)
def moved (i a y z h u : Form) := lam i fun j =>
  carry 0 i (app a j) (app y j) (app u j) (app z j) (app h j)
def args (k : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun i => k (Relative.isSet i) fun s => k (mapType i) fun m =>
  k (arr i (arrow i)) fun a => k (arr i i) fun y =>
  k (overRow i a y) fun u => k (two m (pulled i a y) u) (body i s m a y u)
def showing (i m a y u z : Form) := all (paths i y z) fun h =>
  two m (pulled i a z) (moved i a y z h u)
def reflexivity := args all fun i _ m a y u _ => showing i m a y u y
def same := lam GluingHorn.fe fun ext => args lam fun i s m a y u p =>
  lam (paths i y y) fun h =>
    let b := pulled i a y
    let v := moved i a y y h u
    let f := lam i fun j =>
      let z := app y j
      let r := refl z
      let g := lam (eq z z) fun l => app (lam (two a j z) id) (carry 0 i (app a j) z (app u j) z l)
      ap g (four s z z r (app h j))
    carry 0 (rows i b) (app m b) u p v (five ext i b u v f)
theorem sameChecked : Every .empty (same 0) (arr GluingHorn.fe reflexivity 0) :=
  validate (by unfold accepts; decide +kernel)
def rule := args all fun i _ m a y u _ => all (arr i i) (showing i m a y u)
def simplify := lam GluingHorn.fe fun ext => lam reflexivity fun beginAt =>
  args lam fun i s m a y u p => lam (arr i i) fun z => lam (paths i y z) fun h =>
    let start := app (six beginAt i s m a y u) p
    let r := five ext i (const i i) y z h
    let c := lam (arr i i) (showing i m a y u)
    app (carry 0 (arr i i) c y start z r) h
theorem simplified : Every .empty (simplify 0) (arr GluingHorn.fe (arr reflexivity rule) 0) :=
  validate (by unfold accepts; decide +kernel)
def op := evaluate (simplify 0) extProof.read (.two .app (same 0) extProof.read)
theorem ready : Every .empty op (rule 0) :=
  (simplified.app GluingHorn.feTyped).app (sameChecked.app GluingHorn.feTyped)
end Reindex

end RSTT.FlatParameters.Derivation.Glue36
