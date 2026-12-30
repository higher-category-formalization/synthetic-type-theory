import FlatParameters.LocalPair

/-! Locality of dependent sums. The contractibility of the base
classifier fiber supplies the comparison at a constant map. -/

namespace RSTT.FlatParameters.Derivation.LocalFamilies
open TT Script Sorting PointedRezk
set_option maxRecDepth 17000
set_option maxHeartbeats 3800000

def sigmaSpec (n : Nat) := piT (U n) fun t => piT (U n) fun a =>
  piT (arr a (U n)) fun p => arr (localType t a)
    (arr (piT a fun x => localType t (app p x)) (localType t (sig a (app p))))


def backAt (t h b w : Script) :=
  let f := lam t fun j => fst (app w j)
  let g := lam t fun j => snd (app w j)
  app (bin b f (fst (app h f))) g

def inv (t a p h b : Script) := lam (arr t (sig a (app p))) fun w => fst (backAt t h b w)

def pointLaw (t a p b : Script) (r : Script → Script) :=
  piT a fun x => piT (app p x) fun y =>
    let u := app (con t a) x
    let v := app (con t (app p x)) y
    let read := lam (toY t a x) fun z => fst (app (bin b u z) v)
    path (app read (r x)) (pair (sig a (app p)) x y)

def pairsSpec := piT (U 0) fun t => piT (U 0) fun a =>
  piT (arr a (U 0)) fun p => piT (localType t a) fun h => piT (stage t a p) fun b =>
    arr (pointLaw t a p b (canonical t a))
      (pointLaw t a p b fun x => fst (app h (app (con t a) x)))

def moveSpec := piT (U 0) fun x => piT (contr x) fun h => piT x fun s =>
  piT (U 0) fun y => piT (arr x y) fun f => piT y fun z =>
    arr (path (app f s) z) (path (app f (fst h)) z)

def moveTerm := lam (U 0) fun x => lam (contr x) fun h => lam x fun s =>
  lam (U 0) fun y => lam (arr x y) fun f => lam y fun z =>
    lam (path (app f s) z) fun r =>
      joinPath 0 y (app f (fst h)) (app f s) z (ap f (app (snd h) s)) r

theorem moveChecked : Every .empty moveTerm.read moveSpec.read :=
  verified (t := moveTerm) (a := moveSpec) 80 (by unfold derivable; decide +kernel)

def pairsProof := lam moveSpec fun move => lam (U 0) fun t => lam (U 0) fun a => lam (arr a (U 0)) fun p =>
  lam (localType t a) fun h => lam (stage t a p) fun b => lam (pointLaw t a p b (canonical t a)) fun r =>
    let e := sig a (app p)
    lam a fun x => lam (app p x) fun y =>
      let u := app (con t a) x
      let v := app (con t (app p x)) y
      let read := lam (toY t a x) fun z => fst (app (bin b u z) v)
      let q := canonical t a x
      app (bin (bin (bin move (toY t a x) (app h u)) q e) read (pair e x y)) (bin r x y)

theorem pairsChecked : Every .empty pairsProof.read (arr moveSpec pairsSpec).read :=
  verified (t := pairsProof) (a := arr moveSpec pairsSpec) 100 (by unfold derivable; decide +kernel)

def repack (t a p w : Script) :=
  packMap t a p (lam t fun i => fst (app w i)) (lam t fun i => snd (app w i))

def endo (e m : Script) := piT e fun z => path (app m z) z
def onMaps (t m w : Script) := lam t fun j => app m (app w j)

def endoSpec := piT (U 0) fun t => piT (U 0) fun e => piT (arr e e) fun m =>
  arr (endo e m) (piT (arr t e) fun w =>
    piT (fiberT e (con t e) (onMaps t m w)) fun z => path (app (con t e) (fst z)) w)

def endoTerm := lam (extType 0) fun ext =>
  lam (U 0) fun t => lam (U 0) fun e => lam (arr e e) fun m =>
  lam (endo e m) fun r => lam (arr t e) fun w =>
    let d := onMaps t m w
    lam (fiberT e (con t e) d) fun z =>
      let law := lam t fun i => app r (app w i)
      let path := app (bin (bin ext t (lam t fun _ => e)) d w) law
      joinPath 0 (arr t e) (app (con t e) (fst z)) d w (snd z) path

theorem endoChecked : Every .empty endoTerm.read (arr (extType 0) endoSpec).read :=
  verified (t := endoTerm) (a := arr (extType 0) endoSpec) 90 (by unfold derivable; decide +kernel)

def rep (a p : Script) :=
  let e := sig a (app p)
  lam e fun z => pair e (fst z) (snd z)

def rightSpec := piT (U 0) fun t => piT (U 0) fun a =>
  piT (arr a (U 0)) fun p =>
    let e := sig a (app p)
    piT (arr t e) fun w => piT (fiberT e (con t e) (onMaps t (rep a p) w)) fun z =>
      path (app (con t e) (fst z)) w

def repSpec := piT (U 0) fun a => piT (arr a (U 0)) fun p => endo (sig a (app p)) (rep a p)

def repTarget := piT (U 0) fun a => piT (arr a (U 0)) fun p =>
  let e := sig a (app p)
  piT e fun z => path (pair e (fst z) (snd z)) z

def repTerm := lam (U 0) fun a => lam (arr a (U 0)) fun p =>
  lam (sig a (app p)) (restore a p)

theorem repChecked : Every .empty repTerm.read repTarget.read :=
  verified (t := repTerm) (a := repTarget) 90 (by unfold derivable; decide +kernel)

theorem repGoal : Every .empty repSpec.read (U 1).read :=
  verified (t := repSpec) (a := U 1) 90 (by unfold derivable; decide +kernel)

theorem repBeta : Conv repTarget.read repSpec.read := by
  exact .bind (.refl _) (.bind (.refl _) (.bind (.refl _) (.two (.symm .beta) (.refl _))))

def rightTerm := lam repSpec fun restoreAt => lam endoSpec fun finish =>
  lam (U 0) fun t => lam (U 0) fun a => lam (arr a (U 0)) fun p =>
    let e := sig a (app p)
    bin (bin finish t e) (rep a p) (bin restoreAt a p)

theorem rightChecked : Every .empty rightTerm.read (arr repSpec (arr endoSpec rightSpec)).read :=
  verified (t := rightTerm) (a := arr repSpec (arr endoSpec rightSpec)) 100 (by unfold derivable; decide +kernel)

def readPair (t e g : Script) := lam e fun v => path (app g (app (con t e) v)) v

def pointwise (t a p g : Script) :=
  let e := sig a (app p)
  piT a fun x => piT (app p x) fun y =>
    app (readPair t e g) (pair e x y)

def byPairsSpec := piT (U 0) fun t => piT (U 0) fun a => piT (arr a (U 0)) fun p =>
  let e := sig a (app p)
  piT (arr (arr t e) e) fun g => arr (pointwise t a p g)
    (piT e (app (readPair t e g)))

def byPairs := lam (U 0) fun t => lam (U 0) fun a => lam (arr a (U 0)) fun p =>
  let e := sig a (app p)
  lam (arr (arr t e) e) fun g => lam (pointwise t a p g) fun h =>
    lam e fun z => split z (readPair t e g) h

theorem byPairsChecked : Every .empty byPairs.read byPairsSpec.read :=
  verified (t := byPairs) (a := byPairsSpec) 95 (by unfold derivable; decide +kernel)

def byPairsGoal := piT (U 0) fun t => piT (U 0) fun a => piT (arr a (U 0)) fun p =>
  let e := sig a (app p)
  piT (arr (arr t e) e) fun g => arr (pointwise t a p g)
    (triangles e g (con t e))

theorem byPairsTarget : Every .empty byPairsGoal.read (U 1).read :=
  verified (t := byPairsGoal) (a := U 1) 95 (by unfold derivable; decide +kernel)

theorem byPairsBeta : Conv byPairsSpec.read byPairsGoal.read := by
  exact .bind (.refl _) (.bind (.refl _) (.bind (.refl _) (.bind (.refl _)
    (.bind (.refl _) (.bind (.refl _) .beta)))))

theorem splitChecked : Every .empty byPairs.read byPairsGoal.read :=
  byPairsChecked.conv byPairsTarget byPairsBeta

end RSTT.FlatParameters.Derivation.LocalFamilies
