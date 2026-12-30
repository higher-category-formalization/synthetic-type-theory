import FlatParameters.VertexAssembly

namespace RSTT.FlatParameters.Derivation.Promotion.Vertices
open TT TT.Form TT.Induction Disjunction Horn Geometry Relative
set_option maxRecDepth 32000
set_option maxHeartbeats 6200000

def V (k i j : Form) := all (ord meet j i) fun p =>
  all I fun y => eq (four k y i j p) (four k lo i j p)
def projections (u : Form) (c : Form) :=
  arr (TT.innerAt (projection true I u)) (arr (TT.innerAt (projection false I u)) c)

def detection := all (domain I) fun d =>
  arr (TT.innerAt d)
    (projections (west I lo d) (projections (north I hi d)
    (all (arr I (pathSystem I meet d)) fun k =>
      arr (V k lo lo) (arr (V k hi lo) (arr (V k hi hi) (eq (app k lo) (app k hi)))))))

def rawProj (u : Form) (c : Form) :=
  arr (inside I lo hi meet (projection true I u)) (arr (inside I lo hi meet (projection false I u)) c)
def rawV (k i j : Form) := fixedAt I lo meet k i j
def rawDetection := all (domain I) fun d =>
  arr (inside I lo hi meet d)
    (rawProj (west I lo d) (rawProj (north I hi d)
    (all (arr I (pathSystem I meet d)) fun k =>
      arr (rawV k lo lo) (arr (rawV k hi lo) (arr (rawV k hi hi) (eq (app k lo) (app k hi)))))))

theorem detectionTyped (Γ : Env) : Judges Γ (detection 0) (.univ 1) :=
  closed (TT.checked 160 (by decide +kernel)) Γ

theorem innerBeta : Conv (rawDetection 0) (detection 0) :=
  ((conversion _ _ 60).get (by decide +kernel)).down

end RSTT.FlatParameters.Derivation.Promotion.Vertices
