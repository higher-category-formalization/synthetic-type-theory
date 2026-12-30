import FlatParameters.DiagramRule

namespace RSTT.FlatParameters.Derivation.Principal
open TT TT.Form TT.Induction Disjunction Horn Relative.Lattice CutComposition
set_option maxRecDepth 22000
set_option maxHeartbeats 5300000

def diagramRule :=
  all (arr Form.I (U 0)) fun t => arr (CutComposition.segal t)
    (diagrams Form.I Form.lo Form.hi meet (constant .botLe) (constant .leTop)
      (constant .leSelf) cutAt t)
theorem diagramTyped (Γ : Env) : Judges Γ operation (diagramRule 0) := by
  have v : Judges Γ (shift 0 family) (expanded 0) := expandedTyped.closed 0 Γ
  have h := (((((((v.app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app
    (.basic .meet)).app (.basic .intervalSet)).app (.basic .botLe)).app (.basic .leTop)).app
    (.basic .orderUnique)
  have t := (((h.app (.basic .leSelf)).app (.basic .join)).app (.basic .meetAssoc)).app
    (.basic .meetComm)
  exact (((t.app (.basic .joinComm)).app (.basic .meetAbsorb)).app (meetHTyped Γ)).app
    (Relative.Shift.packedResult Γ)

def ki := fiber Form.I meet
def slices := all Form.I (app ki)
def index := project Form.I meet
def startAt := lam Form.I low
def stopAt := lam Form.I CutComposition.diag

theorem cutTyped (Γ : Env) : Judges Γ (cutAt 0) (arr Form.I slices 0) := by
  let a := Form.I 0
  let Δ := (Γ.bind a).bind a
  let j := free 0
  let i := free 1
  let v := two meet j i
  let s := two meet v i
  let t := two meet j (two meet i i)
  have ext : Extends Δ [a,a] := Extends.bind (Extends.bind Extends.empty _) _
  have u : Judges Δ (v 2) a := ofOld (g:=[a,a]) (TT.checked 60 rfl) ext
  have l : Judges Δ (s 2) a := ofOld (g:=[a,a]) (TT.checked 60 rfl) ext
  have r : Judges Δ (t 2) a := ofOld (g:=[a,a]) (TT.checked 60 rfl) ext
  have e : Judges Δ (three (constant .meetAssoc) j i i 2) (eq s t 2) :=
    ofOld (g:=[a,a]) (TT.checked 60 rfl) ext
  have f : Judges Δ (ap (app meet j) (app (constant .leSelf) i) 2) (eq t v 2) :=
    ofOld (g:=[a,a]) (TT.checked 60 rfl) ext
  have k : Judges Δ (K i 2) (.univ 0) := ofOld (g:=[a,a]) (TT.checked 60 rfl) ext
  have w : Judges Δ (CutComposition.pt Form.I meet i v (below Form.I meet (constant .meetAssoc) (constant .leSelf) i j) 2) (app ki i 2) := by
    have p := Judges.pack k u ((Judges.basic .interval).concat l r u e f)
    exact p.conv (i:=0) (ofOld (g:=[a,a]) (TT.checked 75 rfl) ext) (.symm .beta)
  exact .lam (.basic .interval) (.lam (.basic .interval) w)

end RSTT.FlatParameters.Derivation.Principal
