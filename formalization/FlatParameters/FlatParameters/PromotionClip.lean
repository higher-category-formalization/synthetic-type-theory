import FlatParameters.PromotionExtremes

/-! Specialization to the interval constants and the chosen endpoint proofs. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Corners
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 4900000

open Relative.Lattice (bottomJoin topMeet topJoin)

def lines := initial I lo meet join
def cut (x : Expr) := Expr.two .app (evaluate (evaluate x (I 0) (lo 0)) (hi 0) (meet 0)) (join 0)

def beginProof := app (five entry I lo hi meet join) starts
def endProof := two (five exit I lo hi meet join) stops low

theorem upTyped (Γ : Env) : Judges Γ (beginProof 0) (beginAt I lo lines 0) := by
  have h : Judges Γ (entry 0) (entryType 0) := entryChecked.closed 0 Γ
  exact (((((h.app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app
    (.basic .meet)).app (.basic .join)).app (startsTyped Γ)
theorem downTyped (Γ : Env) : Judges Γ (endProof 0) (endAt I hi lines 0) := by
  have h : Judges Γ (exit 0) (exitType 0) := exitChecked.closed 0 Γ
  exact ((((((h.app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app
    (.basic .meet)).app (.basic .join)).app (stopsTyped Γ)).app (.basic .botLe)

def bot := four (four Relative.Lattice.bottom I lo meet join)
  low (constant .meetComm) (constant .joinComm) (constant .joinAbsorb)
def top := five Relative.Lattice.meetHigh I hi meet (constant .leTop) (constant .meetComm)
def upper := six Relative.Lattice.high I hi meet join top (constant .joinAbsorb)
def sameAt := five Relative.Lattice.repeatSelf I meet join same (constant .joinAbsorb)

theorem botTyped (Γ : Env) : Judges Γ (bot 0) (bottomJoin I lo join 0) := by
  have h : Judges Γ (Relative.Lattice.bottom 0) (Relative.Lattice.bottomType 0) :=
    Relative.Lattice.bottomChecked.closed 0 Γ
  exact (((((((h.app (.basic .interval)).app (.basic .lo)).app (.basic .meet)).app
      (.basic .join)).app (.basic .botLe)).app (.basic .meetComm)).app (.basic .joinComm)).app
      (.basic .joinAbsorb)
theorem topTyped (Γ : Env) : Judges Γ (top 0) (topMeet I hi meet 0) := by
  have h : Judges Γ (Relative.Lattice.meetHigh 0) (Relative.Lattice.meetHighType 0) :=
    Relative.Lattice.meetHighChecked.closed 0 Γ
  exact ((((h.app (.basic .interval)).app (.basic .hi)).app (.basic .meet)).app
    (.basic .leTop)).app (.basic .meetComm)
theorem upperTyped (Γ : Env) : Judges Γ (upper 0) (topJoin I hi join 0) := by
  have h : Judges Γ (Relative.Lattice.high 0) (Relative.Lattice.highType 0) :=
    Relative.Lattice.highChecked.closed 0 Γ
  exact (((((h.app (.basic .interval)).app (.basic .hi)).app (.basic .meet)).app
    (.basic .join)).app (topTyped Γ)).app (.basic .joinAbsorb)
theorem sameAtTyped (Γ : Env) : Judges Γ (sameAt 0) (reflexive I join 0) := by
  have h : Judges Γ (Relative.Lattice.repeatSelf 0) (Relative.Lattice.selfType 0) :=
    Relative.Lattice.selfChecked.closed 0 Γ
  exact ((((h.app (.basic .interval)).app (.basic .meet)).app (.basic .join)).app
    (.basic .leSelf)).app (.basic .joinAbsorb)

def mid (x : Expr) :=
  evaluate (evaluate (cut x) (.basic .meetComm) (.basic .joinComm)) (.basic .meetAbsorb) (bot 0)

theorem firstTyped (Γ : Env) : Judges Γ (mid (atFirst 0)) (first I lines join 0) := by
  have h : Judges Γ (atFirst 0) (firstType 0) := firstChecked.closed 0 Γ
  have v := ((((h.app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app
    (.basic .meet)).app (.basic .join)
  exact (((v.app (.basic .meetComm)).app (.basic .joinComm)).app (.basic .meetAbsorb)).app
    (botTyped Γ)
theorem lastTyped (Γ : Env) : Judges Γ (mid (atLast 0)) (last I lines join 0) := by
  have h : Judges Γ (atLast 0) (lastType 0) := lastChecked.closed 0 Γ
  have v := ((((h.app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app
    (.basic .meet)).app (.basic .join)
  exact (((v.app (.basic .meetComm)).app (.basic .joinComm)).app (.basic .meetAbsorb)).app
    (botTyped Γ)

def zero := evaluate (cut zeroOp) (bot 0) (low 0)
def one := evaluate (cut oneOp) (bot 0) (top 0)

theorem zeroTyped (Γ : Env) : Judges Γ zero (eq (app lines lo) (constLine I lo) 0) := by
  have h : Judges Γ zeroOp (zeroType 0) := zeroReady.closed 0 Γ
  have v := ((((h.app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app
    (.basic .meet)).app (.basic .join)
  exact (v.app (botTyped Γ)).app (.basic .botLe)
theorem oneTyped (Γ : Env) : Judges Γ one (eq (app lines hi) (ident I) 0) := by
  have h : Judges Γ oneOp (oneType 0) := oneReady.closed 0 Γ
  have v := ((((h.app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app
    (.basic .meet)).app (.basic .join)
  exact (v.app (botTyped Γ)).app (topTyped Γ)

def initialSegments := result I lo hi meet lines beginProof endProof
def assembled :=
  let h := evaluate (evaluate (intervalArgs assemblyOp) (same 0) (lines 0)) (join 0) (sameAt 0)
  let k := evaluate (evaluate h (beginProof 0) (endProof 0)) (mid (atFirst 0)) (mid (atLast 0))
  Expr.two .app (evaluate k zero (upper 0)) one

theorem segmentsTyped (Γ : Env) : Judges Γ assembled (initialSegments 0) := by
  have h := ((((assemblyTyped Γ).app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app
    (.basic .meet)
  have v : Judges Γ (lines 0) (op I 0) := ofOld (g:=[]) (TT.checked 75 rfl) Extends.empty
  have k := ((((h.app (.basic .intervalSet)).app (.basic .leSelf)).app v).app
    (.basic .join)).app (sameAtTyped Γ)
  have p := (((k.app (upTyped Γ)).app (downTyped Γ)).app (firstTyped Γ)).app (lastTyped Γ)
  exact ((p.app (zeroTyped Γ)).app (upperTyped Γ)).app (oneTyped Γ)

end RSTT.FlatParameters.Derivation.Promotion.Corners
