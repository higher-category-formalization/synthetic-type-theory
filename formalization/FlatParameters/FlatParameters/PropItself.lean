import FlatParameters.Converse

/-! Propositionality of the predicate giving paths between any two
points. Normalize at the first point before comparing the paths. -/
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

namespace Selection
open Script Sorting

def selfType (i : Nat) := piT (U i) fun a => isProp (isProp a)

def selfBody (i : Nat) := lam (normalizeType i) fun normal => lam (extType i) fun ext =>
  lam (U i) fun a => lam (isProp a) fun f => lam (isProp a) fun g =>
    let e := bin ext a (lam a fun x => piT a (path x))
    app (bin e f g) (lam a fun x =>
      let d := bin ext a (lam a (path x))
      app (bin d (app f x) (app g x)) (lam a fun y =>
        let p := bin f x y
        let q := bin g x y
        let r := normalized i a x (app f x) y
        let w := bin (bin normal a x) (app f x) y
        joinPath i (path x y) p r q (reversePath i (path x y) r p (app w p)) (app w q)))

def selfInputs (i : Nat) := arr (normalizeType i) (arr (extType i) (selfType i))

theorem selfBodyTyped :
    Every .empty (selfBody 0).read (selfInputs 0).read :=
  verified (t := selfBody 0) (a := selfInputs 0) 80 (by unfold derivable; decide +kernel)
def selfProof := bin (selfBody 0) (normalizePaths 0) extProof

theorem selfTyped : Every .empty selfProof.read (selfType 0).read :=
  (selfBodyTyped.app normalizePathsTyped).app funext

end Selection
end RSTT.FlatParameters.Derivation
