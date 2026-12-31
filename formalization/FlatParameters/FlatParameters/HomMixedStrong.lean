import FlatParameters.HomMixedWeak

/-! Strong function extensionality at mixed levels. The specified
pointwise map still computes on reflexivity. -/
namespace RSTT.FlatParameters.Derivation.HomLocality
open TT Script
set_option maxRecDepth 36000
set_option maxHeartbeats 6400000
set_option pp.maxSteps 3000
namespace Large
def contractions := piT (U 0) fun a => piT (arr a (U 1)) fun p =>
  piT (piT a (app p)) fun f => contr (homSpace a p f)

def spaces := lam collectAt fun rearrangePair =>
  lam (weakTypeAt 0 1) fun weak => lam (basedType 1) fun singletonSpace =>
  lam (U 0) fun a => lam (arr a (U 1)) fun p =>
  lam (piT a (app p)) fun f =>
  let r := lam a fun x => lam (app p x) (path (app f x))
  let w := app (app (app weak a) (lam a fun x => point (app p x) (app f x)))
    (lam a fun x => app (app singletonSpace (app p x)) (app f x))
  app (app (app (app rearrangePair a) p) r) w

def spacesArgs := arr collectAt (arr (weakTypeAt 0 1) (arr (basedType 1) contractions))
theorem spacesChecked : Every .empty spaces.read spacesArgs.read :=
  verified (t:=spaces) (a:=spacesArgs) 75 (by unfold derivable; decide +kernel)
def spacesOp := evaluate (app spaces gatherOp).read weakOp (shift 1 (based 0).read)
theorem spacesTyped (Γ : Env) : Judges Γ spacesOp contractions.read :=
  (((spacesChecked.app gatherReady).closed 0 Γ).app (weakTyped Γ)).app (basedTyped.closed 1 Γ)

def strong := piT (U 0) fun a => piT (arr a (U 1)) fun p =>
  let d := piT a (app p)
  piT d fun f => piT d fun g => eqv (path f g) (hom a f g) (happly 1 a p f g)
def recognize := lam (systemType 1) fun system => lam contractions fun k =>
  lam (U 0) fun a => lam (arr a (U 1)) fun p =>
  let d := piT a (app p)
  lam d fun f =>
    let c := app (app (app (app system d) (lam d (hom a f))) f) (lam a fun x => refl (app f x))
    app c (app (app (app k a) p) f)
def recognizeArgs := arr (systemType 1) (arr contractions strong)
theorem recognizeChecked : Every .empty recognize.read recognizeArgs.read :=
  verified (t:=recognize) (a:=recognizeArgs) 65 (by unfold derivable; decide +kernel)
def strongOp := evaluate recognize.read (shift 1 systemProof.read) spacesOp
theorem strongTyped (Γ : Env) : Judges Γ strongOp strong.read :=
  ((recognizeChecked.closed 0 Γ).app (identitySystem Γ 1)).app (spacesTyped Γ)

end Large
end RSTT.FlatParameters.Derivation.HomLocality
