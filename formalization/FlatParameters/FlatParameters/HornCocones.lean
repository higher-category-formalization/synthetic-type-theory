import FlatParameters.HornCone

namespace RSTT.FlatParameters.Derivation.Seam
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 18000
set_option maxHeartbeats 4800000

/-! Extend a boundary along the Segal equivalence. The entire
family of cones is transported in one step. -/

def atRestriction (a b e m t x y h k : Form) :=
  all (tri a m) fun u => all (proofAt b e u) fun w =>
    pathPair b e t x y h u (app k (pair (shape a b e m) u w))

def withProof (a b e m t x y h : Form) :=
  sum (arr (tri a m) t) fun f => all (tri a m) fun u =>
    arr (proofAt b e u) (pathPair b e t x y h u (app f u))

def lifting :=
  lam alongType fun d =>
  request lam fun a b e m _ t seg x y h =>
  lam (family a b e m t x y h) fun data =>
    let v := tri a m
    let r := shape a b e m
    let j := lam r fst
    let p := lam (arr v t) fun f => compose r f j
    let k := lam r fun z => fst (two data (fst z) (snd z))
    let mat := lam (arr r t) (atRestriction a b e m t x y h)
    let s := lam v fun u => lam (proofAt b e u) fun w => snd (two data u w)
    two (five d (arr v t) (arr r t) p seg mat) k s

def liftingType := request all fun a b e m _ t _ x y h =>
  arr (family a b e m t x y h) (withProof a b e m t x y h)

theorem liftingChecked : Every .empty (lifting 0) (arr alongType liftingType 0) :=
  validate (by unfold accepts; decide +kernel)

def liftOp := app lifting alongEquiv
theorem liftReady : Every .empty (liftOp 0) (liftingType 0) :=
  liftingChecked.app alongChecked

end RSTT.FlatParameters.Derivation.Seam
