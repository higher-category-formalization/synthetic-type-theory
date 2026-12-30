import FlatParameters.BoundaryReturns

/-! The marked boundary projects by an equivalence to two elements of the pointed section type. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

namespace Vertical
open Script Sorting

def leftType (i : Nat) := context i piT fun s a p x =>
  triangles (flagged s p x) (fromPair i s a p x) (toPair i s a p x)
def leftBody (i : Nat) := lam (reconstructType i) fun k =>
  context i lam fun s a p x =>
    let b := Selection.boundary s p
    let f := flagged s p x
    let g := fromPair i s a p x
    let h := toPair i s a p x
    lam f fun z =>
      split z (lam f fun w => path (app g (app h w)) w)
        (lam b fun v => lam (liftAt p x v) fun r => bin (bin (bin k s a) p x) v r)
def leftInputs (i : Nat) := arr (reconstructType i) (leftType i)

def rightType (i : Nat) := context i piT fun s a p x =>
  triangles (endpoints s p x) (toPair i s a p x) (fromPair i s a p x)
def rightBody (i : Nat) := lam (firstType i) fun k => lam (secondType i) fun l =>
  context i lam fun s a p x =>
    let b := endpoints s p x
    let d := fiberT s p x
    let g := fromPair i s a p x
    let h := toPair i s a p x
    lam b fun z =>
      split z (lam b fun w => path (app h (app g w)) w)
        (lam d fun v => lam d fun w =>
          let m := span i s a p x v w
          let t := fun u => bin (bin (bin u s a) p x) v w
          pairPath i d d (start s p x m (snd v)) v (finish i s a p x m (snd v)) w
            (t k) (t l))
def rightInputs (i : Nat) := arr (firstType i) (arr (secondType i) (rightType i))

def isoType (i : Nat) := context i piT fun s a p x =>
  eqv (flagged s p x) (endpoints s p x) (toPair i s a p x)
def isoBody (i : Nat) := lam (leftType i) fun l => lam (rightType i) fun r =>
  lam (qinvType i) fun qi => context i lam fun s a p x =>
    let t := fun u => bin (bin u s a) p x
    let q := bin qi (flagged s p x) (endpoints s p x)
    bin (bin q (toPair i s a p x) (fromPair i s a p x)) (t l) (t r)
def isoInputs (i : Nat) := arr (leftType i) (arr (rightType i) (arr (qinvType i) (isoType i)))

theorem leftBodyTyped : Every .empty (leftBody 0).read (leftInputs 0).read :=
  verified (t := leftBody 0) (a := leftInputs 0) 80 (by unfold derivable; decide +kernel)

theorem rightBodyTyped : Every .empty (rightBody 0).read (rightInputs 0).read :=
  verified (t := rightBody 0) (a := rightInputs 0) 80 (by unfold derivable; decide +kernel)

theorem isoBodyTyped : Every .empty (isoBody 0).read (isoInputs 0).read :=
  verified (t := isoBody 0) (a := isoInputs 0) 80 (by unfold derivable; decide +kernel)


def leftProof := app (leftBody 0) restored
def rightProof := bin (rightBody 0) (first 0) returned
theorem leftTyped : Every .empty leftProof.read (leftType 0).read :=
  leftBodyTyped.app restoredTyped
theorem rightTyped : Every .empty rightProof.read (rightType 0).read :=
  (rightBodyTyped.app firstTyped).app returnedTyped

def endComparison := bin (isoBody 0) leftProof rightProof
theorem endComparisonTyped :
    Every .empty endComparison.read (arr (qinvType 0) (isoType 0)).read :=
  (isoBodyTyped.app leftTyped).app rightTyped

def isEquiv (i : Nat) := Expr.two .app (shift i endComparison.read) (qinvRule i).read
theorem isEquivTyped (Γ : Env) (i : Nat) : Judges Γ (isEquiv i) (isoType i).read := by
  have q : Judges Γ (shift i endComparison.read) ((qinvType i).read.fn (isoType i).read) :=
    endComparisonTyped.closed i Γ
  exact q.applyFn (qinv Γ i)

end Vertical
end RSTT.FlatParameters.Derivation
