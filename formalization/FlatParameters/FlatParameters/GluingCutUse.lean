import FlatParameters.GluingCutTriangles

/-! If Q is covered locally by the whole-domain case and the face,
then the cut family inherits orthogonality to the face. -/

namespace RSTT.FlatParameters.Derivation.GluingHorn
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 28000
set_option maxHeartbeats 5200000

def atCanon (y z : Form) := tested all fun t h q d w l r m c j =>
  let a := cutAt t q d
  all (flatAt t a) fun f => all t fun i => all (app q i) fun v =>
    let s := app (restr t h a) f
    let b := five y t h q d f
    eq (two (applyTerm z t h q d w l r m c j s b) i v) (two f i v)

def givenCanon (y : Form) := arr localRule (all extended fun z => arr (atBoundary z)
  (arr (atCanon y z) coveredTest))

def promote := lam canonType fun y => lam localRule fun u => lam extended fun z =>
  lam (atBoundary z) fun b => lam (atCanon y z) fun a =>
  tested lam fun t h q d w l r m c j =>
    let f := fun g => four (six g t h q d w l) r m c j
    two (six u t h q d (f z) (f b)) (four y t h q d) (f a)

theorem promoteChecked : Every .empty (promote 0) (all canonType givenCanon 0) :=
  validate (by unfold accepts; decide +kernel)

def realArgs := arr localRule (all extended fun z => arr (atBoundary z)
  (arr (atSection z) coveredTest))

theorem realTarget : Every .empty (realArgs 0) (.univ 1) :=
  validate (by unfold accepts; decide +kernel)

theorem promoteBeta : Conv (givenCanon canonTerm 0) (realArgs 0) :=
  ((conversion _ _ 96).get (by decide +kernel)).down

def realize := app promote canonTerm
theorem realChecked : Every .empty (realize 0) (realArgs 0) := by
  have p : Every .empty (realize 0) (givenCanon canonTerm 0) := promoteChecked.app canonChecked
  exact p.conv realTarget promoteBeta

def finish := lam realArgs fun form => lam triangleArgs fun prove =>
  lam leftRule fun f => lam rightRule fun g => lam qi fun u => lam conclusion fun op =>
    two op coveredTest (app form (three prove f g u))

def finishType := arr realArgs (arr triangleArgs (arr leftRule (arr rightRule
  (arr qi (arr conclusion coveredTest)))))

theorem finishChecked : Every .empty (finish 0) (finishType 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.GluingHorn
