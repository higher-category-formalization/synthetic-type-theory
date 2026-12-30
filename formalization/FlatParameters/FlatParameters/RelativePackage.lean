import FlatParameters.RelativeTransfer

namespace RSTT.FlatParameters.Derivation.Relative.Shift
open TT TT.Form TT.Induction Disjunction Horn Lattice
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

/-! A composable pair with two tail conditions. Retain the full
coherent Segal filler, including its corner path, and add clipping
of its long edge at the same parameter. -/

def includeClip :=
  lam Seam.coherentType fun fill => lam attachType fun add =>
  pairArgs lam fun a b e m s v w r d n u high rep low mh abs t seg x y p i l g =>
    let z := app (six (six fill a b e m s v) w r t seg x y) p
    let append := four (six (six add a b e m s v) w r d n u high) rep low mh abs
    three (six append t seg x y p i) l g z

def packedType := pairArgs all fun a b e m _ v w r d _ _ _ _ _ _ _ t _ x y p i _ _ =>
  augmented a b e m v w r d t x y p i

def includeInputs := arr Seam.coherentType (arr attachType packedType)

theorem includeChecked : Every .empty (includeClip 0) (includeInputs 0) :=
  validate (by unfold accepts; decide +kernel)

def packedOp := evaluate (includeClip 0) Seam.coherentOp attachOp

theorem packedTyped (Γ : Env) : Judges Γ packedOp (packedType 0) := by
  have h : Judges Γ (includeClip 0) (includeInputs 0) := includeChecked.closed 0 Γ
  exact (h.app (Seam.coherentTyped Γ)).app (attachTyped Γ)

def packed := applyLaws packedOp

def complete (t x y p i : Form) :=
  sum (Seam.target t x y p) fun z =>
    clippedEdge Form.I Lattice.meet TT.diagonal (fst z) i

def completeType :=
  all (U 0) fun t => arr (TT.segal t)
  (all (arr Form.I t) fun x => all (arr Form.I t) fun y =>
  all (eq (app x Form.hi) (app y Form.lo)) fun p => all Form.I fun i =>
  arr (tailAt Form.I Form.hi Lattice.join x i)
    (arr (tailAt Form.I Form.hi Lattice.join y i) (complete t x y p i)))

theorem packedResult (Γ : Env) : Judges Γ packed (completeType 0) := by
  have h := ((((((((packedTyped Γ).app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app
    (.basic .meet)).app (.basic .intervalSet)).app (.basic .botLe)).app (.basic .leTop)).app
    (.basic .orderUnique)
  have k := (((h.app (.basic .leSelf)).app (.basic .join)).app (aboveTyped Γ)).app (joinHTyped Γ)
  exact (((k.app (twiceTyped Γ)).app (joinBTyped Γ)).app (meetHTyped Γ)).app (.basic .joinAbsorb)

end RSTT.FlatParameters.Derivation.Relative.Shift
