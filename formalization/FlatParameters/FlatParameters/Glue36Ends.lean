import FlatParameters.Glue36Map
import FlatParameters.MatchingSquare
import FlatParameters.MatchingPoint

/-! Postcompose with the concrete endpoint projections of the gluing construction. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap family glued)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

namespace Ends
def gl (b a c f j : Form) := glued a c f (eq j b)
def read (r : Bool) (b e a c f : Form) : Form :=
  match r with
  | false => lam (gl b a c f b) (VerticalTransport.begin b)
  | true => lam (gl b a c f e) fst
def args (k : Disjunction.Binder) (d : Form → Form → Form → Form) :=
  k (U 0) fun a => k (U 0) fun b => k (arr a b) (d a b)
def projection (r : Bool) (b e : Form) := args all fun a c f =>
  isEquiv (gl b a c f (if r then e else b)) (if r then c else a) (read r b e a c f)
def post := all (U 0) fun a => all (U 0) fun b => all (arr a b) fun f =>
  all (arr b a) fun g => arr (isEquiv b a g)
    (arr (all a fun z => eq (app g (app f z)) z) (isEquiv a b f))
def postBody := lam Matching.postType fun h => lam Matching.identicalType fun iden =>
  lam (U 0) fun a => lam (U 0) fun b => lam (arr a b) fun f =>
  lam (arr b a) fun g => lam (isEquiv b a g) fun e =>
    two (six h a b a f g (lam a id)) e (app iden a)
theorem postChecked : Every .empty (postBody 0) (arr Matching.postType (arr Matching.identicalType post) 0) :=
  validate (by unfold accepts; decide +kernel)
def postOp := evaluate (postBody 0) Matching.postOp Matching.idOp
theorem postTyped (Γ : Env) : Judges Γ postOp (post 0) := by
  have k : Judges Γ (postBody 0) (arr Matching.postType (arr Matching.identicalType post) 0) :=
    postChecked.closed 0 Γ
  exact (k.app (Matching.postTyped Γ)).app (Matching.idTyped Γ)

def atInputs (k : Disjunction.Binder) (i b e : Form)
    (d : Form → Form → Form → Form → Form) :=
  k (arr i (U 0)) fun a => k (arr (app a b) (app a e)) fun f =>
  k (shiftType i e a) fun g => k (compatible b a f g) (d a f g)
def atEnd (i b e a f g h j : Form) := app (insert i b e a f g h) j
def target (b e a f j : Form) := gl b (app a b) (app a e) f j
def stationary (e a g : Form) := all (app a e) fun z => eq (two g e z) z
def initialRule (i b e : Form) := atInputs all i b e fun a f g h =>
  isEquiv (app a b) (target b e a f b) (atEnd i b e a f g h b)
def finalRule (i b e : Form) := atInputs all i b e fun a f g h =>
  arr (stationary e a g) (isEquiv (app a e) (target b e a f e) (atEnd i b e a f g h e))
def inputs (r : Bool) (d : Form → Form → Form → Form) :=
  arr post (all (U 0) fun i => all i fun b => all i fun e => arr (projection r b e) (d i b e))
def initialBody := lam post fun k => lam (U 0) fun i => lam i fun b => lam i fun e =>
  lam (projection false b e) fun q => atInputs lam i b e fun a f g h =>
    let y := app a b
    let z := app a e
    six k y (target b e a f b) (atEnd i b e a f g h b) (read false b e y z f) (three q y z f) (lam y refl)
def finalBody := lam post fun k => lam (U 0) fun i => lam i fun b => lam i fun e =>
  lam (projection true b e) fun q => atInputs lam i b e fun a f g h =>
    let y := app a b
    let z := app a e
    lam (stationary e a g) fun m =>
      six k z (target b e a f e) (atEnd i b e a f g h e) (read true b e y z f) (three q y z f) m
theorem initialChecked : Every .empty (initialBody 0) (inputs false initialRule 0) :=
  validate (by unfold accepts; decide +kernel)
theorem finalChecked : Every .empty (finalBody 0) (inputs true finalRule 0) :=
  validate (by unfold accepts; decide +kernel)
end Ends

end RSTT.FlatParameters.Derivation.Glue36
