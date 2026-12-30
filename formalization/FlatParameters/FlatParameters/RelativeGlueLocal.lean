import FlatParameters.ComparisonConclusion

/-! Identity types of a T-local type are T-local. The test T is
arbitrary and may have no point in the ambient context. -/
namespace RSTT.FlatParameters.Derivation.RelativeGluing
open TT Script Sorting PointedRezk
set_option maxRecDepth 24000
set_option maxHeartbeats 3900000

def paths (t a x : Script) := lam a fun y => arr t (path x y)
def constant (t x : Script) := lam t fun _ => x
def package (t a x : Script) := sig a (app (paths t a x))
def apex (t a x : Script) := pair (package t a x) x (constant t (refl x))
def motive (t a : Script) := lam a fun x => lam a fun y =>
  lam (arr t (path x y)) fun s => path (apex t a x) (pair (package t a x) y s)

def pointInd := piT (U 0) fun t => piT (U 0) fun b => piT (U 0) fun x =>
  piT (arr x (arr t b)) fun r => arr (eqv x (arr t b) r)
    (piT (piT x fun i => piT x fun j => arr (hom t (app r i) (app r j)) (U 0)) fun m =>
      arr (piT x fun i => app (bin m i i) (lam t fun w => refl (app (app r i) w)))
        (piT x fun i => piT x fun j => piT (hom t (app r i) (app r j)) (app (bin m i j))))

theorem pointIndTyped : Every .empty Relative.homOp pointInd.read := Relative.homReady

def coneType := piT (U 0) fun t => piT (U 0) fun a => arr (localType t a)
  (piT a fun x => contr (package t a x))

def cone := lam pointInd fun k =>
  lam (U 0) fun t => lam (U 0) fun a => lam (localType t a) fun h =>
    let e := app (bin (bin k t a) a (con t a)) h
    let z := bin e (motive t a) (lam a fun x => refl (apex t a x))
    lam a fun x =>
      let d := package t a x
      let b := lam a fun y => lam (arr t (path x y)) (app (bin z x y))
      pair (contr d) (apex t a x) (lam d fun v => split v (lam d (path (apex t a x))) b)

theorem coneChecked : Every .empty cone.read (arr pointInd coneType).read :=
  verified (t:=cone) (a:=arr pointInd coneType) 65 (by unfold derivable; decide +kernel)

def enc (t a x y : Script) :=
  encodePath 0 a (paths t a x) x (constant t (refl x)) y

def compare (t a x y p : Script) := path (app (enc t a x y) p) (constant t p)
def compareType := piT (U 0) fun t => piT (U 0) fun a => piT a fun x =>
  piT a fun y => piT (path x y) (compare t a x y)
def compareTerm := lam (U 0) fun t => lam (U 0) fun a => lam a fun x =>
  lam a fun y => lam (path x y) fun p =>
    elim 0 a x (lam a fun z => lam (path x z) (compare t a x z))
      (refl (constant t (refl x))) y p

theorem compareChecked : Every .empty compareTerm.read compareType.read :=
  verified (t:=compareTerm) (a:=compareType) 65 (by unfold derivable; decide +kernel)

def localIdType := piT (U 0) fun t => piT (U 0) fun a =>
  arr (localType t a) (piT a fun x => piT a fun y => localType t (path x y))

def localId := lam (systemType 0) fun sys => lam (extType 0) fun ext =>
  lam coneType fun k => lam compareType fun c =>
  lam (U 0) fun t => lam (U 0) fun a => lam (localType t a) fun h =>
  lam a fun x => lam a fun y =>
    let q := path x y
    let d := arr t q
    let b := app (bin k t a) h
    let v := bin (bin sys a (paths t a x)) x (constant t (refl x))
    let w := bin v (app b x) y
    let l := bin ext q (lam q fun _ => d)
    let p := app (bin l (enc t a x y) (con t q)) (bin (bin c t a) x y)
    transport 0 (arr q d) (lam (arr q d) (eqv q d)) (enc t a x y) w (con t q) p
def localInputs := arr (systemType 0) (arr (extType 0) (arr coneType (arr compareType localIdType)))

theorem localChecked : Every .empty localId.read localInputs.read :=
  verified (t:=localId) (a:=localInputs) 75 (by unfold derivable; decide +kernel)

def localIdOp := evaluate (evaluate localId.read systemProof.read extProof.read)
  (.two .app cone.read Relative.homOp) compareTerm.read

theorem localIdTyped : Every .empty localIdOp localIdType.read :=
  by
    have x := coneChecked.app pointIndTyped
    have t := localChecked.app systemTyped
    have v := t.app Derivation.funext
    exact (v.app x).app compareChecked

end RSTT.FlatParameters.Derivation.RelativeGluing
