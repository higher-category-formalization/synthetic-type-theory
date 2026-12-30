import FlatParameters.LocalFunctions

/-! A point and a path for maps into a dependent sum, together with
the value of the point over a constant section. -/

namespace RSTT.FlatParameters.Derivation.LocalFamilies
open TT Script Sorting PointedRezk
set_option maxRecDepth 17000
set_option maxHeartbeats 3400000

def over (t p f : Script) := piT t fun j => app p (app f j)

def packMap (t a p f g : Script) :=
  lam t fun j => pair (sig a (app p)) (app f j) (app g j)

def solution (t a p f g : Script) :=
  let e := sig a (app p)
  fiberT e (con t e) (packMap t a p f g)

def stage (t a p : Script) :=
  piT (arr t a) fun f => piT (fiberT a (con t a) f) fun _ =>
    piT (over t p f) (solution t a p f)

def computes (t a p m : Script) :=
  piT a fun x => piT (app p x) fun y =>
    let r := bin m (app (con t a) x) (canonical t a x)
    path (fst (app r (app (con t (app p x)) y))) (pair (sig a (app p)) x y)

def stepSpec := piT (U 0) fun t => piT (U 0) fun a =>
  piT (arr a (U 0)) fun p => arr (piT a fun x => localType t (app p x))
    (sig (stage t a p) (computes t a p))

def seed (t a p : Script) :=
  piT a fun x => piT (arr t (app p x)) (solution t a p (app (con t a) x))

def seedRule (t a p b : Script) :=
  piT a fun x => piT (app p x) fun y =>
    path (fst (bin b x (app (con t (app p x)) y))) (pair (sig a (app p)) x y)

def startSpec := piT (U 0) fun t => piT (U 0) fun a =>
  piT (arr a (U 0)) fun p => arr (piT a fun x => localType t (app p x))
    (seed t a p)

def seedTerm := lam (extType 0) fun ext =>
  lam (U 0) fun t => lam (U 0) fun a => lam (arr a (U 0)) fun p =>
  lam (piT a fun x => localType t (app p x)) fun k =>
    let e := sig a (app p)
    let c := con t a
    let beginAt := lam a fun x => lam (arr t (app p x)) fun g =>
      let u := fst (bin k x g)
      let b := pair e x (fst u)
      let goal := packMap t a p (app c x) g
      let path := lam t fun v =>
        ap (lam (app p x) (pair e x)) (atArg t (app p x) (snd u) v)
      let q := app (bin (bin ext t (lam t fun _ => e)) (app (con t e) b) goal) path
      pair (solution t a p (app c x) g) b q
    beginAt

theorem startChecked : Every .empty seedTerm.read (arr (extType 0) startSpec).read :=
  verified (t := seedTerm) (a := arr (extType 0) startSpec) 90 (by unfold derivable; decide +kernel)


def leftSpec := piT (U 0) fun t => piT (U 0) fun a =>
  piT (arr a (U 0)) fun p => piT (piT a fun x => localType t (app p x)) fun k =>
    let e := sig a (app p)
    piT a fun x => piT (app p x) fun y =>
      let g := app (con t (app p x)) y
      path (pair e x (fst (fst (bin k x g)))) (pair e x y)

def leftTerm := lam (U 0) fun t => lam (U 0) fun a => lam (arr a (U 0)) fun p =>
  lam (piT a fun x => localType t (app p x)) fun k =>
    let e := sig a (app p)
    lam a fun x => lam (app p x) fun y =>
      ap (lam (app p x) (pair e x)) (returnAt t (app p x) (app k x) y)

theorem leftChecked : Every .empty leftTerm.read leftSpec.read :=
  verified (t := leftTerm) (a := leftSpec) 90 (by unfold derivable; decide +kernel)

def seedSpec := piT (U 0) fun t => piT (U 0) fun a =>
  piT (arr a (U 0)) fun p => arr (piT a fun x => localType t (app p x))
    (sig (seed t a p) (seedRule t a p))

def ruleOn (s : Script) := piT (U 0) fun t => piT (U 0) fun a =>
  piT (arr a (U 0)) fun p => piT (piT a fun x => localType t (app p x)) fun k =>
    seedRule t a p (bin (bin s t a) p k)

def seedBuild := lam startSpec fun s => lam (ruleOn s) fun r =>
  lam (U 0) fun t => lam (U 0) fun a => lam (arr a (U 0)) fun p =>
  lam (piT a fun x => localType t (app p x)) fun k =>
    pair (sig (seed t a p) (seedRule t a p)) (bin (bin s t a) p k) (bin (bin r t a) p k)

def seedBuildSpec := piT startSpec fun s => arr (ruleOn s) seedSpec

theorem buildChecked : Every .empty seedBuild.read seedBuildSpec.read :=
  verified (t := seedBuild) (a := seedBuildSpec) 90 (by unfold derivable; decide +kernel)


def seedWrapper := lam seedBuildSpec fun combine => lam (arr (extType 0) startSpec) fun b =>
  lam (extType 0) fun e => app combine (app b e)
def wrapperSpec := piT seedBuildSpec fun _ => piT (arr (extType 0) startSpec) fun b =>
  piT (extType 0) fun e => arr (ruleOn (app b e)) seedSpec
theorem wrapperChecked : Every .empty seedWrapper.read wrapperSpec.read :=
  verified (t := seedWrapper) (a := wrapperSpec) 90 (by unfold derivable; decide +kernel)

def concrete := piT (extType 0) fun e => arr (ruleOn (app seedTerm e)) seedSpec
def simplified := arr (extType 0) (arr leftSpec seedSpec)

theorem buildTarget : Every .empty simplified.read (U 1).read :=
  verified (t := simplified) (a := U 1) 90 (by unfold derivable; decide +kernel)

theorem buildBeta : Conv concrete.read simplified.read := by
  refine .bind (.refl _) (.bind ?_ (.refl _))
  refine .bind (.refl _) ?_
  refine .bind (.refl _) ?_
  refine .bind (.refl _) ?_
  refine .bind (.refl _) ?_
  refine .bind (.refl _) ?_
  refine .bind (.refl _) ?_
  refine .two ?_ (.refl _)
  refine .trans (.one (.two (.two (.two (.two (.two (.two .beta (.refl _)) (.refl _)) (.refl _)) (.refl _)) (.refl _)) (.refl _))) ?_
  refine .trans (.one (.two (.two (.two (.two (.two .beta (.refl _)) (.refl _)) (.refl _)) (.refl _)) (.refl _))) ?_
  refine .trans (.one (.two (.two (.two (.two .beta (.refl _)) (.refl _)) (.refl _)) (.refl _))) ?_
  refine .trans (.one (.two (.two (.two .beta (.refl _)) (.refl _)) (.refl _))) ?_
  refine .trans (.one (.two (.two .beta (.refl _)) (.refl _))) ?_
  refine .trans (.one (.two .beta (.refl _))) ?_
  refine .trans (.one .beta) ?_
  exact .fst

def seedProof := bin (bin seedWrapper seedBuild seedTerm) extProof leftTerm

theorem seedChecked : Every .empty seedProof.read seedSpec.read := by
  have w : Every .empty (bin seedWrapper seedBuild seedTerm).read concrete.read :=
    (wrapperChecked.app buildChecked).app startChecked
  exact ((w.conv buildTarget buildBeta).app funext).app leftChecked

end RSTT.FlatParameters.Derivation.LocalFamilies
