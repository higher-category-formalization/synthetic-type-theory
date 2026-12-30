import FlatParameters.VertexInduction

namespace RSTT.FlatParameters.Derivation.Promotion.Vertices
open TT TT.Form TT.Induction Disjunction Horn Geometry Relative
set_option maxRecDepth 32000
set_option maxHeartbeats 6200000

def dependentSections (b d : Form) := all b (app d)
def reindex (a j d : Form) := lam a fun z => app d (app j z)
def restrictTo (a b j d : Form) := lam (dependentSections b d) fun f => lam a fun z => app f (app j z)
def locality (a b j d : Form) :=
  isEquiv (dependentSections b d) (dependentSections a (reindex a j d)) (restrictTo a b j d)
def inputs (bind : Disjunction.Binder)
    (k : Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun a => bind (U 0) fun b => bind (arr a b) fun j =>
  bind (arr b (U 0)) fun d => bind (locality a b j d) (k a b j d)
def relation (a b j d : Form) :=
  let t := dependentSections b d
  lam t fun f => lam t fun g =>
    lam (boundary a (restrictTo a b j d) f g) (extension a b j f g)
def baseInd := inputs lam fun a b j d _ =>
  let t := dependentSections b d
  lam t fun f =>
    let p := Relative.pointed a (app (restrictTo a b j d) f)
    pair (extension a b j f f p) (Relative.pointed b f)
      (lam a fun i => refl (refl (app f (app j i))))
def baseIndType := inputs all fun a b j d _ =>
  all (dependentSections b d) fun f =>
    extension a b j f f (Relative.pointed a (app (restrictTo a b j d) f))
def stepInd := inputs all fun a b j d _ =>
  all (dependentSections b d) fun f =>
    three (relation a b j d) f f (Relative.pointed a (app (restrictTo a b j d) f))
def useInd := lam dependentHomType fun h => lam stepInd fun z => inputs lam fun a b j d e =>
  let t := dependentSections b d
  app (six h a (reindex a j d) t (restrictTo a b j d) e (relation a b j d)) (five z a b j d e)
def raw := inputs all fun a b j d _ =>
  let t := dependentSections b d
  all t fun f => all t fun g =>
    all (boundary a (restrictTo a b j d) f g) (three (relation a b j d) f g)
def typed := inputs all fun a b j d _ =>
  let t := dependentSections b d
  all t fun f => all t fun g =>
    all (boundary a (restrictTo a b j d) f g) (extension a b j f g)
def useIndType := arr dependentHomType (arr stepInd raw)
theorem baseIndChecked : Every .empty (baseInd 0) (baseIndType 0) :=
  validate (by unfold accepts; decide +kernel)
theorem stepIndChecked : Every .empty (stepInd 0) (.univ 1) :=
  validate (by unfold accepts; decide +kernel)
theorem stepBeta : Conv (stepInd 0) (baseIndType 0) := by
  iterate 6 apply Conv.bind (Conv.refl _)
  apply Conv.trans (.two (.two .beta (.refl _)) (.refl _))
  apply Conv.trans (.two .beta (.refl _))
  exact .beta

theorem useIndChecked : Every .empty (useInd 0) (useIndType 0) :=
  validate (by unfold accepts; decide +kernel)

theorem typedChecked : Every .empty (typed 0) (U 1 0) :=
  validate (by unfold accepts; decide +kernel)

theorem rawBeta : Conv (raw 0) (typed 0) := by
  iterate 8 apply Conv.bind (Conv.refl _)
  apply Conv.trans (.two (.two .beta (.refl _)) (.refl _))
  apply Conv.trans (.two .beta (.refl _))
  exact .beta

def liftOp := evaluate (useInd 0) dependentHomOp (baseInd 0)
theorem liftReady : Every .empty liftOp (typed 0) :=
  ((useIndChecked.app dependentHomReady).app (baseIndChecked.conv stepIndChecked stepBeta.symm)).conv typedChecked rawBeta

end RSTT.FlatParameters.Derivation.Promotion.Vertices
