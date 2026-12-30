import FlatParameters.RelativeClampEdges

namespace RSTT.FlatParameters.Derivation.Relative.Shift
open TT TT.Form TT.Induction Disjunction Horn Lattice
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

def atThin :=
  lam (clipBoundary true) fun p => lam (clipBoundary false) fun q => lam (againstType false) fun k =>
  clipArgs lam fun a b e m s v w r d n low high t seg f i h =>
  lam a fun j =>
    let supply := fun z => five (six (six z a b e m s v) w r d n low high) t seg f i h
    let cmp := six (six k a b e m s v) w r t seg (clipMap a m n f i) (clipped a m f i)
    three cmp (supply p) (supply q) (app (thin a m d) j)

def thinRaw := clipArgs all fun a _ _ m _ _ _ _ d n _ _ _ _ f i _ =>
  all a fun j =>
    let z := app (thin a m d) j
    eq (app (clipMap a m n f i) z) (app (axisMap false a m (clipped a m f i)) z)

def thinInputs := arr (clipBoundary true) (arr (clipBoundary false) (arr (againstType false) thinRaw))

theorem thinChecked : Every .empty (atThin 0) (thinInputs 0) :=
  validate (by unfold accepts; decide +kernel)

def thinType := clipArgs all fun a _ _ m _ _ _ _ _ n _ _ _ _ f i _ =>
  all a fun j => eq (app f (two n j (two m j i))) (app f (two m j i))

theorem thinBeta : Conv (thinRaw 0) (thinType 0) := by
  iterate 18 apply Conv.bind (Conv.refl _)
  apply Conv.two
  · apply Conv.trans .beta
    repeat' first
      | exact Conv.refl _
      | exact Conv.trans (.one .beta) .fst
      | exact Conv.trans (.one (.one .beta)) (.trans (.one .snd) .fst)
      | apply Conv.two
  · apply Conv.trans .beta
    apply Conv.trans .beta
    repeat' first
      | exact Conv.refl _
      | exact Conv.trans (.one .beta) .fst
      | apply Conv.two

theorem thinTarget : Every .empty (arr (againstType false) thinType 0) (.univ 1) :=
  validate (by unfold accepts; decide +kernel)

def beforeThin := evaluate (atThin 0) (firstEdge 0) (secondEdge 0)
theorem beforeThinReady : Every .empty beforeThin (arr (againstType false) thinType 0) :=
  ((thinChecked.app firstReady).app secondReady).conv thinTarget (.bind (.refl _) thinBeta)

def computed := Expr.two .app beforeThin compareR
theorem computedTyped (Γ : Env) : Judges Γ computed (thinType 0) := by
  have h : Judges Γ beforeThin (arr (againstType false) thinType 0) := beforeThinReady.closed 0 Γ
  exact h.app (compareRTyped Γ)

end RSTT.FlatParameters.Derivation.Relative.Shift
