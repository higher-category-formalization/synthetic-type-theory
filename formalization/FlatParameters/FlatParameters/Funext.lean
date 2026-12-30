import FlatParameters.WeakFunext
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

open Script

def point (a v : Script) := sig a (path v)
def root (a v : Script) := pair (point a v) v (refl v)
def based (i : Nat) := lam (U i) fun a => lam a fun v =>
  let d := point a v
  pair (contr d) (root a v) (lam d fun z =>
    split z (lam d (path (root a v))) (lam a fun w => lam (path v w) fun p =>
      elim i a v (lam a fun t => lam (path v t) fun q =>
        path (root a v) (pair d t q)) (refl (root a v)) w p))
def basedType (i : Nat) := piT (U i) fun a => piT a fun v => contr (point a v)

def reversePath (i : Nat) (a x y q : Script) :=
  elim i a x (lam a fun u => lam (path x u) fun _ => path u x) (refl x) y q
def hom (a f g : Script) := piT a fun x => path (app f x) (app g x)
def extTypeAt (i j : Nat) := piT (U i) fun a => piT (arr a (U j)) fun p =>
  let d := piT a (app p)
  piT d fun f => piT d fun g => arr (hom a f g) (path f g)

def extBodyAt (i j : Nat) := lam (weakTypeAt i j) fun weak =>
  lam (basedType j) fun sing =>
  lam (U i) fun a => lam (arr a (U j)) fun p =>
  let d := piT a (app p)
  lam d fun f => lam d fun g => lam (hom a f g) fun h =>
    let atX := fun x => point (app p x) (app f x)
    let e := piT a atX
    let c := app (app (app weak a) (lam a atX))
      (lam a fun x => app (app sing (app p x)) (app f x))
    let take := lam e fun t => lam a fun x => fst (app t x)
    let ctr := app take (fst c)
    let walk := fun v k =>
      let w := lam a fun x => pair (atX x) (app v x) (app k x)
      let reach := ap take (app (snd c) w)
      joinPath i d ctr (app take w) v reach (eta v)
    let first := walk f (lam a fun x => refl (app f x))
    joinPath i d f ctr g (reversePath i d ctr f first) (walk g h)

def extInputsAt (i j : Nat) := arr (weakTypeAt i j) (arr (basedType j) (extTypeAt i j))

def extType (i : Nat) := extTypeAt i i
def extBody (i : Nat) := extBodyAt i i
def extInputs (i : Nat) := extInputsAt i i

theorem basedTyped :
    Every .empty (based 0).read (basedType 0).read :=
  verified (t := based 0) (a := basedType 0) 80 (by unfold derivable; decide +kernel)
theorem extBodyTyped :
    Every .empty (extBody 0).read (extInputs 0).read :=
  verified (t := extBody 0) (a := extInputs 0) 80 (by unfold derivable; decide +kernel)

def extProof := app (app (extBody 0) weakProof) (based 0)

theorem funext : Every .empty extProof.read (extType 0).read :=
  (extBodyTyped.app weakFunext).app basedTyped


theorem functionExtensionality (Γ : Env) (i : Nat) :
    Judges Γ (shift i extProof.read) (extType i).read := funext.closed i Γ

theorem weakExtensionality (Γ : Env) (i : Nat) :
    Judges Γ (shift i weakProof.read) (weakType i).read := weakFunext.closed i Γ

end RSTT.FlatParameters.Derivation
