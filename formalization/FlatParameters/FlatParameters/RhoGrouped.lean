import FlatParameters.RhoTriple

/-! Eliminate the two-edge base horn and the displayed horn above it. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT Script Sorting
set_option maxRecDepth 24000
set_option maxHeartbeats 4300000

namespace Outer

def viaTriple (op a b : Script) (p : Script → Script → Script) (aim : Script → Script)
    (body : Script → Script → Script → Script) :=
  let q := lam a fun x => lam b (p x)
  let r := sig a fun x => sig b (p x)
  act op a b q (lam r aim) (lam a fun x => lam b fun y => lam (p x y) (body x y))
def groupedStep (n : Nat) := lam (tripleType n n) fun large =>
  lam (tripleType n 0) fun small =>
  withPoint n lam fun i b x a =>
    let d := displayedHorn i b x a
    let y := arr i x
    let e := shared i b x
    lam (arr d (U n)) fun c =>
      lam (constructors i b x a fun f s g t p z => app c (group i b x a f s g t p z)) fun h =>
        let atBase := fun z => piT (overEdgePair i b x a z) fun w => app c (pair d z w)
        let elim := act large y y (based i b x) (lam e atBase)
            (lam y fun f => lam y fun g => lam (bin (based i b x) f g) fun p =>
          let z := pair e f (pair (remaining i b x f) g p)
          let r := fun s t => codeAtPoint x a (app f b) (app g b) p (app s b) (app t b)
          viaTriple small (line i a f) (line i a g) r (fun w => app c (pair d z w))
            (fun s t u => bin (bin (bin h f s) g t) p u))
        lam d fun z => split z c elim

def groupedType (n : Nat) := withPoint n piT fun i b x a =>
  let d := displayedHorn i b x a
  piT (arr d (U n)) fun c =>
    arr (constructors i b x a fun f s g t p e => app c (group i b x a f s g t p e))
      (piT d (app c))

def groupedArgs (n : Nat) := arr (tripleType n n) (arr (tripleType n 0)
  (groupedType n))
theorem groupedChecked0 : Every .empty (groupedStep 0).read (groupedArgs 0).read :=
  verified (t := groupedStep 0) (a := groupedArgs 0) 80 (by unfold derivable; decide +kernel)
theorem groupedChecked1 : Every .empty (groupedStep 1).read (groupedArgs 1).read :=
  verified (t := groupedStep 1) (a := groupedArgs 1) 80 (by unfold derivable; decide +kernel)
def groupedProof (n : Nat) :=
  bin (groupedStep n) (tripleTerm n n) (tripleTerm n 0)
theorem groupedReady0 : Every .empty (groupedProof 0).read (groupedType 0).read :=
  (groupedChecked0.app tripleChecked0).app tripleChecked0
theorem groupedReady1 : Every .empty (groupedProof 1).read (groupedType 1).read :=
  (groupedChecked1.app tripleLarge).app tripleChecked1

end Outer
end RSTT.FlatParameters.Derivation.Promotion.Rho
