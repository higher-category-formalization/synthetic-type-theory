import FlatParameters.PointedUniqueness
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

namespace Selection
open Script Sorting

def property (s p t r : Script) := lam s (localAt s p t r)
def chosen (s p t r x : Script) := tagged s p (property s p t r) x
def lifts (s a p t r : Script) := piT a (chosen s p t r)
def compare (s a p t r : Script) :=
  piT a (coherentPath s p (property s p t r))
def uniqueAt (s a p t r : Script) := piT a fun x => isProp (chosen s p t r x)

def necessaryType (n : Nat) := parameters n piT fun s a p t r =>
  arr (uniqueAt s a p t r) (compare s a p t r)
def necessaryBody (n : Nat) := lam (eraseType n) fun cut =>
  parameters n lam fun s a p t r =>
  lam (uniqueAt s a p t r) fun k => lam a fun x =>
    bin (bin (bin cut s a) p (property s p t r)) x (app k x)
def necessaryInputs (n : Nat) := arr (eraseType n) (necessaryType n)

def sufficientType (n : Nat) := parameters n piT fun s a p t r =>
  arr (compare s a p t r) (uniqueAt s a p t r)
def sufficientBody (n : Nat) := lam (localType n) fun l => lam (returnType n) fun extend =>
  parameters n lam fun s a p t r =>
    let q := property s p t r
    let w := app (bin (bin l s a) p t) r
    lam (compare s a p t r) fun k => lam a fun x =>
      app (bin (bin (bin extend s a) p q) x w) (app k x)
def sufficientInputs (n : Nat) := arr (localType n) (arr (returnType n) (sufficientType n))

def liftsType (n : Nat) := parameters n piT fun s a p t r =>
  arr (compare s a p t r) (isProp (lifts s a p t r))
def liftsBody (n : Nat) := lam (sufficientType n) fun enough => lam (extType n) fun ext =>
  parameters n lam fun s a p t r =>
    let v := lifts s a p t r
    let w := bin ext a (lam a (chosen s p t r))
    lam (compare s a p t r) fun k => lam v fun f => lam v fun g =>
      let c := bin (bin (bin enough s a) p t) r k
      app (bin w f g) (lam a fun x => bin (app c x) (app f x) (app g x))
def liftsInputs (n : Nat) := arr (sufficientType n) (arr (extType n) (liftsType n))

theorem necessaryBodyTyped :
    Every .empty (necessaryBody 0).read (necessaryInputs 0).read :=
  verified (t := necessaryBody 0) (a := necessaryInputs 0) 80 (by unfold derivable; decide +kernel)
theorem sufficientBodyTyped :
    Every .empty (sufficientBody 0).read (sufficientInputs 0).read :=
  verified (t := sufficientBody 0) (a := sufficientInputs 0) 80 (by unfold derivable; decide +kernel)
theorem liftsBodyTyped :
    Every .empty (liftsBody 0).read (liftsInputs 0).read :=
  verified (t := liftsBody 0) (a := liftsInputs 0) 80 (by unfold derivable; decide +kernel)

def necessary := app (necessaryBody 0) (erase 0)
def sufficient := bin (sufficientBody 0) localProof returnProof
def liftProof := bin (liftsBody 0) sufficient extProof

theorem necessaryTyped : Every .empty necessary.read (necessaryType 0).read :=
  necessaryBodyTyped.app eraseTyped
theorem sufficientTyped : Every .empty sufficient.read (sufficientType 0).read :=
  (sufficientBodyTyped.app localProofTyped).app returnTyped
theorem liftProofTyped : Every .empty liftProof.read (liftsType 0).read :=
  (liftsBodyTyped.app sufficientTyped).app funext

end Selection
end RSTT.FlatParameters.Derivation
