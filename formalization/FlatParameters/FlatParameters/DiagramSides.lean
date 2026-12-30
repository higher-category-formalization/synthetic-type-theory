import FlatParameters.DiagramComposition

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Compose
open Script Sorting
def secondType (n : Nat) := withSections n piT fun a _ _ t _ f _ k j _ p _ x h =>
  Inverses.agree a f (assemble a t h) (app (showAt a k p j) x)
def secondBody (n : Nat) := lam (extType n) fun ext =>
  withSections n lam fun a _ _ t _ f _ k j _ p _ x h =>
    let g := assemble a t h
    let r := showAt a k p j
    lam a fun s => app (bin (bin ext a p) (app g (app f s)) (bin r x s))
      (lam a fun i => app (fst (snd (snd (app h i)))) s)
def secondInputs (n : Nat) := arr (extType n) (secondType n)
def storedType (n : Nat) := withSections n piT fun a _ _ t _ _ f k j v p _ _ h =>
  Inverses.agree a f (assemble a t h) (app (showAt a k p j) (store a k v f h))
def storedBody (n : Nat) := lam (extType n) fun ext =>
  withSections n lam fun a _ _ t _ _ f k j v p _ _ h =>
    let g := assemble a t h
    let r := showAt a k p j
    lam a fun s => app (bin (bin ext a p) (app g (app f s)) (bin r (store a k v f h) s))
      (lam a fun i => app (snd (snd (snd (app h i)))) s)
def storedInputs (n : Nat) := arr (extType n) (storedType n)
theorem secondBodyTyped : Every .empty (secondBody 0).read (secondInputs 0).read :=
  verified (t := secondBody 0) (a := secondInputs 0) 80 (by unfold derivable; decide +kernel)

theorem storedBodyTyped : Every .empty (storedBody 0).read (storedInputs 0).read :=
  verified (t := storedBody 0) (a := storedInputs 0) 80 (by unfold derivable; decide +kernel)


def second := app (secondBody 0) extProof
theorem secondTyped : Every .empty second.read (secondType 0).read := secondBodyTyped.app funext
def stored := app (storedBody 0) extProof
theorem storedTyped : Every .empty stored.read (storedType 0).read := storedBodyTyped.app funext
end Compose
end RSTT.FlatParameters.Derivation
