import FlatParameters.Zip
import FlatParameters.TotalMap
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000


open Script

def onPair (a b c d f g : Script) :=
  lam (prod a b) fun z => pair (prod c d) (app f (fst z)) (app g (snd z))

def onPairLaw (i : Nat) (a b c d f g u v l r : Script) :=
  let m := onPair a b c d f g
  let n := onPair c d a b u v
  let s := prod a b
  lam s fun z => split z (lam s fun w => path (app n (app m w)) w)
    (lam a fun x => lam b fun y =>
      pairPath i a b (app u (app f x)) x (app v (app g y)) y (app l x) (app r y))

def productType (i : Nat) := piT (U i) fun a => piT (U i) fun b =>
  piT (U i) fun c => piT (U i) fun d => arr (equiv a c) (arr (equiv b d)
    (equiv (prod a b) (prod c d)))
def productInputs (i : Nat) := arr (qinvType i) (productType i)

def productBody (i : Nat) := lam (qinvType i) fun convert =>
  lam (U i) fun a => lam (U i) fun b => lam (U i) fun c => lam (U i) fun d =>
  lam (equiv a c) fun h => lam (equiv b d) fun k =>
  let f := fst h
  let g := fst k
  let u := lam c (select (snd h))
  let v := lam d (select (snd k))
  let l := onPairLaw i a b c d f g u v
    (lam a (selectedLeft a f (snd h))) (lam b (selectedLeft b g (snd k)))
  let r := onPairLaw i c d a b u v f g
    (lam c fun x => snd (fst (app (snd h) x))) (lam d fun y => snd (fst (app (snd k) y)))
  let m := onPair a b c d f g
  let n := onPair c d a b u v
  let e := app (app (app (app convert (prod a b)) (prod c d)) m) n
  pair (equiv (prod a b) (prod c d)) m (app (app e l) r)

theorem productBodyTyped :
    Every .empty (productBody 0).read (productInputs 0).read :=
  verified (t := productBody 0) (a := productInputs 0) 80 (by unfold derivable; decide +kernel)

def productProof (i : Nat) := Expr.two .app (shift i (productBody 0).read) (qinvRule i).read

theorem productAt (Γ : Env) (i : Nat) :
    Judges Γ (productProof i) (productType i).read := by
  have t : Judges Γ (shift i (productBody 0).read) ((qinvType i).read.fn (productType i).read) :=
    productBodyTyped.closed i Γ
  exact t.applyFn (qinv Γ i)

end RSTT.FlatParameters.Derivation
