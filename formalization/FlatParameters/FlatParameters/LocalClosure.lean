import FlatParameters.QinvRule
import FlatParameters.ConstantTotal
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace PointedRezk
open Script Sorting


def closeType (i : Nat) := piT (U i) fun t => arr t (piT (U i) fun a =>
  arr (noVariation t a) (localType t a))

def closeBody (i : Nat) := lam (qinvType i) fun conv => lam (extType i) fun ext =>
  lam (U i) fun t => lam t fun u => lam (U i) fun a => lam (noVariation t a) fun h =>
    let f := con t a
    let g := lam (arr t a) fun v => app v u
    let l := lam a refl
    let r := lam (arr t a) fun v =>
      app (bin (bin ext t (lam t fun _ => a)) (app f (app g v)) v) (bin h v u)
    bin (bin (bin conv a (arr t a)) f g) l r
def closeInputs (i : Nat) := arr (qinvType i) (arr (extType i) (closeType i))

def preserveType (i : Nat) := piT (U i) fun t => piT t fun _ =>
  piT (U i) fun a => piT (arr a (U i)) fun p =>
  piT (piT a fun x => localType t (app p x)) fun _ =>
  piT a fun x => piT (app p x) fun u =>
    let e := piT a (app p)
    localType t (fiberT e (lam e fun f => app f x) u)

def preserveBody (i : Nat) := lam (closeType i) fun close =>
  lam (piType i) fun sections => lam (sigmaType i) fun total => lam (idType i) fun ids =>
  lam (U i) fun t => lam t fun w => lam (U i) fun a => lam (arr a (U i)) fun p =>
  lam (piT a fun x => localType t (app p x)) fun k =>
  lam a fun x => lam (app p x) fun u =>
    let e := piT a (app p)
    let f := lam e fun b => app b x
    let d := lam e fun b => path (app f b) u
    let c := bin (bin sections t a) p k
    let q := app (bin ids t (app p x)) (app k x)
    let b := lam e fun y => bin q (app f y) u
    let m := app (bin (bin total t e) d c) b
    bin (bin close t w) (fiberT e f u) m

def preserveInputs (i : Nat) := arr (closeType i) (arr (piType i)
  (arr (sigmaType i) (arr (idType i) (preserveType i))))

theorem closeBodyTyped :
    Every .empty (closeBody 0).read (closeInputs 0).read :=
  verified (t := closeBody 0) (a := closeInputs 0) 80 (by unfold derivable; decide +kernel)
theorem preserveBodyTyped :
    Every .empty (preserveBody 0).read (preserveInputs 0).read :=
  verified (t := preserveBody 0) (a := preserveInputs 0) 80 (by unfold derivable; decide +kernel)

def closure (i : Nat) :=
  evaluate (shift i (closeBody 0).read) (qinvRule i).read (shift i extProof.read)
def preservation (i : Nat) :=
  evaluate (evaluate (shift i (preserveBody 0).read) (closure i) (shift i piProof.read))
    (shift i sigmaProof.read) (shift i idProof.read)

theorem closureTyped (Γ : Env) (i : Nat) : Judges Γ (closure i) (closeType i).read := by
  have k : Judges Γ (shift i (closeBody 0).read)
      ((qinvType i).read.fn ((extType i).read.fn (closeType i).read)) :=
    closeBodyTyped.closed i Γ
  exact (k.applyFn (qinv Γ i)).applyFn (functionExtensionality Γ i)

theorem preservationTyped (Γ : Env) (i : Nat) :
    Judges Γ (preservation i) (preserveType i).read := by
  have k : Judges Γ (shift i (preserveBody 0).read)
      ((closeType i).read.fn ((piType i).read.fn ((sigmaType i).read.fn
        ((idType i).read.fn (preserveType i).read)))) := preserveBodyTyped.closed i Γ
  have l := (k.applyFn (closureTyped Γ i)).applyFn (piTyped.closed i Γ)
  exact (l.applyFn (sigmaTyped.closed i Γ)).applyFn (idTyped.closed i Γ)

end PointedRezk
end RSTT.FlatParameters.Derivation
