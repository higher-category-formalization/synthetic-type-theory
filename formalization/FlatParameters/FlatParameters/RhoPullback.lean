import FlatParameters.RhoDisplay

/-! An incoming family has a canonical pullback presentation by inserting the reflexivity path. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT Script Sorting
set_option maxRecDepth 24000
set_option maxHeartbeats 4300000

namespace Pullback

def testData (n : Nat) (bind : Script → (Script → Script) → Script)
    (args : Script → Script → Script → Script → Script) :=
  bind (U n) fun a => bind (U n) fun x => bind (arr x (U 0)) fun p =>
  bind (arr a x) (args a x p)
def strict (a p f : Script) := sig a fun u => app p (app f u)
def loose (a x p f : Script) := sig a fun u => over x p (app f u)
def canonical (a x p f : Script) := lam (strict a p f) fun z =>
  pair (loose a x p f) (fst z) (includeAt x p (app f (fst z)) (snd z))
def retract (a x p f : Script) := lam (loose a x p f) fun z =>
  pair (strict a p f) (fst z) (retrieve x p (app f (fst z)) (snd z))
def claim (n : Nat) := testData n piT fun a x p f =>
  eqv (strict a p f) (loose a x p f) (canonical a x p f)
def derive (n : Nat) := lam (identityType n) fun move => lam (qinvType n) fun inv =>
  testData n lam fun a x p f =>
    let t := strict a p f
    let b := loose a x p f
    let g := canonical a x p f
    let h := retract a x p f
    let l := lam t fun z => split z (lam t fun w => path (app h (app g w)) w)
      (lam a fun u => lam (app p (app f u)) fun v => refl (pair t u v))
    let r := lam b fun z => split z (lam b fun w => path (app g (app h w)) w)
      (lam a fun u => lam (over x p (app f u)) fun v =>
        ap (lam (over x p (app f u)) (pair b u)) (bin (bin move x p) (app f u) v))
    bin (bin (bin inv t b) g h) l r
def args (n : Nat) := arr (identityType n) (arr (qinvType n) (claim n))
theorem checked0 : Every .empty (derive 0).read (args 0).read :=
  verified (t := derive 0) (a := args 0) 125 (by unfold derivable; decide +kernel)
theorem checked1 : Every .empty (derive 1).read (args 1).read :=
  verified (t := derive 1) (a := args 1) 125 (by unfold derivable; decide +kernel)
def proof (n : Nat) := evaluate (derive n).read (identity n).read (qinvRule n).read
theorem ready0 (Γ : Env) : Judges Γ (proof 0) (claim 0).read :=
  ((checked0.closed 0 Γ).app (identityTyped Γ 0)).app (qinv Γ 0)
theorem ready1 (Γ : Env) : Judges Γ (proof 1) (claim 1).read :=
  ((checked1.closed 0 Γ).app (identityTyped Γ 1)).app (qinv Γ 1)
end Pullback
end RSTT.FlatParameters.Derivation.Promotion.Rho
