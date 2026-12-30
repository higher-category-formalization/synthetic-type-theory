import FlatParameters.HomPairContract
import FlatParameters.PairAll

/-! Contract the two based paths by separate pair eliminations. -/
namespace RSTT.FlatParameters.Derivation.HomEndpoints
open TT
set_option maxRecDepth 30000
set_option maxHeartbeats 5500000
namespace Paths
open Script

def casesType (i : Nat) := piT (U i) fun x => piT x fun a => piT x fun b =>
  piT x fun c => piT x fun d => piT (separate a b c d)
    (closeAt x a b (value x c d))
def casesBody (i : Nat) := lam (radialType i) fun u =>
  lam (U i) fun x => lam x fun a => lam x fun b =>
  let radialAt := app (app (app u x) a) b
  lam x fun c => lam x fun d => lam (separate a b c d) fun p =>
    split p (lam (separate a b c d) (closeAt x a b (value x c d)))
      (lam (path a c) fun p => app (app (app radialAt c) p) d)
def casesArgs (i : Nat) := arr (radialType i) (casesType i)
theorem casesChecked : Every .empty (casesBody 0).read (casesArgs 0).read :=
  verified (t:=casesBody 0) (a:=casesArgs 0) 60 (by unfold derivable; decide +kernel)

def casesCall (i : Nat) := piT (U i) fun x => piT x fun a => piT x fun b =>
  piT x fun c => piT x fun d =>
    app (lam (prod x x) (atPoint x a b)) (value x c d)
theorem callChecked : Every .empty (casesCall 0).read (.univ 1) :=
  certified (g:=.empty) (t:=casesCall 0 0) 65 (by decide +kernel)

theorem casesChange : Conv (casesType 0).read (casesCall 0).read := by
  iterate 5 apply Conv.bind (.refl _)
  apply Conv.symm
  apply Conv.trans .beta
  apply Conv.bind _ (.refl _)
  apply Conv.trans .beta
  apply Conv.bind
  · exact .two (.refl _) .fst
  · exact .two (.refl _) .snd

def pointsType (i : Nat) := piT (U i) fun x => piT x fun a => piT x fun b =>
  piT (prod x x) (atPoint x a b)
def pointsCall (i : Nat) := piT (U i) fun x => piT x fun a => piT x fun b =>
  piT (prod x x) (app (lam (prod x x) (atPoint x a b)))
theorem pointsSort : Every .empty (pointsType 0).read (.univ 1) :=
  certified (g:=.empty) (t:=pointsType 0 0) 65 (by decide +kernel)
theorem pointsChange : Conv (pointsCall 0).read (pointsType 0).read := by
  iterate 4 apply Conv.bind (.refl _)
  exact .beta
def pointsBody (i : Nat) := lam (casesCall i) fun w =>
  lam (U i) fun x => lam x fun a => lam x fun b =>
  lam (prod x x) fun y =>
    split y (lam (prod x x) (atPoint x a b)) (app (app (app w x) a) b)
def pointsArgs (i : Nat) := arr (casesCall i) (pointsCall i)
theorem pointsChecked : Every .empty (pointsBody 0).read (pointsArgs 0).read :=
  verified (t:=pointsBody 0) (a:=pointsArgs 0) 60 (by unfold derivable; decide +kernel)

def collapse (i : Nat) := piT (U i) fun x => piT (arr x (U i)) fun d =>
  let t := sig x (app d)
  piT t fun z => arr (piT x fun a => piT (app d a) fun b => path z (pair t a b)) (contr t)
def contractBody (i : Nat) := lam (collapse i) fun c => lam (pointsType i) fun w =>
  lam (U i) fun x => lam x fun a => lam x fun b =>
    let h := app (app (app w x) a) b
    app (app (app (app c (prod x x)) (codes x a b)) (center x a b)) h
def contractType (i : Nat) := piT (U i) fun x => piT x fun a => piT x fun b =>
  contr (bundle x a b)
def contractArgs (i : Nat) := arr (collapse i) (arr (pointsType i) (contractType i))
def contract := app (app (contractBody 0) (fun _ => embed PairPaths.collapse))
  (app (pointsBody 0) (app (casesBody 0) (radialBody 0)))
theorem contractBodyChecked : Every .empty (contractBody 0).read (contractArgs 0).read :=
  verified (t:=contractBody 0) (a:=contractArgs 0) 60 (by unfold derivable; decide +kernel)
theorem contractChecked : Every .empty contract.read (contractType 0).read := by
  have h : Every .empty (Script.read (fun _ => embed PairPaths.collapse)) (collapse 0).read := by
    rw [Script.read,raw_embed]
    exact PairPaths.collapseTyped
  exact (contractBodyChecked.app h).app ((pointsChecked.app
      ((casesChecked.app radialChecked).conv callChecked casesChange)).conv pointsSort pointsChange)

end Paths
end RSTT.FlatParameters.Derivation.HomEndpoints
