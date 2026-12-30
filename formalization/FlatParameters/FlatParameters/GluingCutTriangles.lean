import FlatParameters.GluingCutExt
import FlatParameters.GluingCutChoice

/-! Orthogonality of the cut family by the two triangle identities. -/

namespace RSTT.FlatParameters.Derivation.GluingHorn
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 28000
set_option maxHeartbeats 6000000

def triangles (a g f : Form) := all a fun x => eq (app g (app f x)) x
def qi := all (U 0) fun a => all (U 0) fun b =>
  all (arr a b) fun f => all (arr b a) fun g =>
    arr (triangles a g f) (arr (triangles b f g) (isEquiv a b f))

def instanceType (t h q d : Form) :=
  let a := cutAt t q d
  all (rim t h a) fun s => arr (dataAt t h q d s) (flatAt t a)

def resLaw (t h q d g : Form) :=
  all (rim t h (cutAt t q d)) fun s => all (dataAt t h q d s) fun b =>
    equalFace t h q (two g s b) s

def fullData (t h q d : Form) :=
  let a := cutAt t q d
  all (flatAt t a) fun f => dataAt t h q d (app (restr t h a) f)
def origLaw (t h q d g c : Form) :=
  let a := cutAt t q d
  all (flatAt t a) fun f =>
    equalAt t q (two g (app (restr t h a) f) (app c f)) f

def inverse (t h q d g e : Form) :=
  lam (rim t h (cutAt t q d)) fun s => two g s (select t h q s e)

def leftRule := factors all fun t h q d =>
  let a := cutAt t q d
  all (instanceType t h q d) fun g => all (fullData t h q d) fun c => arr (origLaw t h q d g c)
  (all (orthogonal t h d) fun e =>
    triangles (flatAt t a) (inverse t h q d g e) (restr t h a))

def rightRule := factors all fun t h q d =>
  let a := cutAt t q d
  all (instanceType t h q d) fun g => arr (resLaw t h q d g)
  (all (orthogonal t h d) fun e =>
    triangles (rim t h a) (restr t h a) (inverse t h q d g e))

def left := lam closeType fun u => factors lam fun t h q d =>
  let a := cutAt t q d
  lam (instanceType t h q d) fun g => lam (fullData t h q d) fun c => lam (origLaw t h q d g c) fun b =>
  lam (orthogonal t h d) fun e => lam (flatAt t a) fun f =>
    let s := app (restr t h a) f
    three (six u t h q d e f) (app c f) (app g s) (app b f)

def rawLeft := factors all fun t h q d =>
  let a := cutAt t q d
  all (instanceType t h q d) fun g => all (fullData t h q d) fun c => arr (origLaw t h q d g c)
  (all (orthogonal t h d) fun e => all (flatAt t a) fun f =>
    let s := app (restr t h a) f
    eq (two g s (select t h q s e)) f)

theorem leftReady : Every .empty (left 0) (arr closeType rawLeft 0) :=
  validate (by unfold accepts; decide +kernel)

theorem leftTarget : Every .empty (arr closeType leftRule 0) (.univ 1) :=
  validate (by unfold accepts; decide +kernel)

theorem leftBeta : Conv (arr closeType rawLeft 0) (arr closeType leftRule 0) :=
  ((conversion _ _ 75).get (by decide +kernel)).down

theorem leftChecked : Every .empty (left 0) (arr closeType leftRule 0) :=
  leftReady.conv leftTarget leftBeta

def rightTriangle := lam faceExtType fun u => factors lam fun t h q d =>
  let a := cutAt t q d
  lam (instanceType t h q d) fun g => lam (resLaw t h q d g) fun b =>
  lam (orthogonal t h d) fun e => lam (rim t h a) fun s =>
    let v := select t h q s e
    app (six u t h q d (two g s v) s) (two b s v)

def rawRight := factors all fun t h q d =>
  let a := cutAt t q d
  all (instanceType t h q d) fun g => arr (resLaw t h q d g)
  (all (orthogonal t h d) fun e => all (rim t h a) fun s =>
    eq (app (restr t h a) (two g s (select t h q s e))) s)

theorem rightReady : Every .empty (rightTriangle 0) (arr faceExtType rawRight 0) :=
  validate (by unfold accepts; decide +kernel)

theorem rightTarget : Every .empty (arr faceExtType rightRule 0) (.univ 1) :=
  validate (by unfold accepts; decide +kernel)

theorem rightBeta : Conv (arr faceExtType rawRight 0) (arr faceExtType rightRule 0) := by
  iterate 9 apply Conv.bind (.refl _)
  exact .two (.two (.refl _) (.symm .beta)) (.refl _)

theorem rightTriangleChecked : Every .empty (rightTriangle 0) (arr faceExtType rightRule 0) :=
  rightReady.conv rightTarget rightBeta

def localRule := factors all fun t h q d =>
  all (instanceType t h q d) fun g => arr (resLaw t h q d g)
    (all (fullData t h q d) fun c => arr (origLaw t h q d g c) (arr (orthogonal t h d) (orthogonal t h (cutAt t q d))))

def useTriangles := lam leftRule fun l => lam rightRule fun r => lam qi fun u =>
  factors lam fun t h q d =>
  lam (instanceType t h q d) fun g => lam (resLaw t h q d g) fun b =>
  lam (fullData t h q d) fun c => lam (origLaw t h q d g c) fun k => lam (orthogonal t h d) fun e =>
    let a := cutAt t q d
    let x := two (six l t h q d g c) k e
    let y := app (six r t h q d g b) e
    six u (flatAt t a) (rim t h a) (restr t h a) (inverse t h q d g e) x y

def triangleArgs := arr leftRule (arr rightRule (arr qi localRule))

theorem trianglesChecked : Every .empty (useTriangles 0) (triangleArgs 0) :=
  validate (by unfold accepts; decide +kernel)

def coveredTest := tested all fun t h q d _ _ _ _ _ _ =>
  arr (orthogonal t h d) (orthogonal t h (cutAt t q d))

end RSTT.FlatParameters.Derivation.GluingHorn
