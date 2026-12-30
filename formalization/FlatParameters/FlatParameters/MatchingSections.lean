import FlatParameters.MatchingSum

/-! Read a section of a family of marked values as an
underlying diagram with a single label. -/

namespace RSTT.FlatParameters.Derivation.Matching
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

def maps (a p : Form) := all a (app p)
def markers (a p : Form) := all a fun i => arr (app p i) (U 0)
def members (a p q : Form) := all a fun i => sigma (app p i) (app q i)
def conditions (a p q : Form) :=
  lam (maps a p) fun t => all a fun i => two q i (app t i)
def marked (a p q : Form) :=
  Form.sum (maps a p) fun t => all a fun i => two q i (app t i)
def values (a h : Form) := lam a fun i => fst (app h i)
def marks (a h : Form) := lam a fun i => snd (app h i)
def gathering (a p q : Form) :=
  lam (members a p q) fun h => pair (marked a p q) (values a h) (marks a h)
def gathered := all (U 0) fun a => all (arr a (U 0)) fun p =>
  all (markers a p) fun q => isEquiv (members a p q) (marked a p q) (gathering a p q)
theorem gatherTyped (Γ : Env) : Judges Γ distOp (gathered 0) := distTyped Γ

def sections (k : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun a => k (arr a (U 0)) fun p => k (markers a p) fun q =>
  k (U 0) fun b => k (arr b (U 0)) fun u => k (arr (maps a p) b) fun f =>
  k (allMaps (maps a p) (conditions a p q) (along (maps a p) f u)) (body a p q b u f)

def take (a p q b u f g : Form) :=
  lam (members a p q) fun h =>
    pair (sigma b u) (app f (values a h)) (two g (values a h) (marks a h))
def readBody := lam gathered fun dist => lam totalGoal fun tot => lam composite fun cmp =>
  sections lam fun a p q b u f g =>
  lam (isEquiv (maps a p) b f) fun e =>
  lam (atEach (maps a p) (conditions a p q) (along (maps a p) f u) g) fun d =>
    let t := six tot (maps a p) b f (conditions a p q) u g
    let w := piece (maps a p) b f (conditions a p q) u g
    let s := five cmp (members a p q) (marked a p q) (sigma b u) (gathering a p q) w
    two s (three dist a p q) (two t e d)
def readGoal := sections all fun a p q b u f g =>
  arr (isEquiv (maps a p) b f)
    (arr (atEach (maps a p) (conditions a p q) (along (maps a p) f u) g)
      (isEquiv (members a p q) (sigma b u) (take a p q b u f g)))
def readArgs := arr gathered (arr totalGoal (arr composite readGoal))
theorem readChecked : Every .empty (readBody 0) (readArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def readOp := Expr.two .app (evaluate (readBody 0) distOp combinedOp) Factor.composite
theorem readTyped (Γ : Env) : Judges Γ readOp (readGoal 0) := by
  have h : Judges Γ (readBody 0) (readArgs 0) := readChecked.closed 0 Γ
  exact ((h.app (gatherTyped Γ)).app (combinedTyped Γ)).app (compositeReady Γ)

end RSTT.FlatParameters.Derivation.Matching
