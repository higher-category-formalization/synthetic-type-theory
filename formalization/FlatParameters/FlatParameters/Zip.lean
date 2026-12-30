import FlatParameters.QinvRule

/-! Split a section of a pointwise product. The first component can
lie one universe lower than the second. -/
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

open Script

def prod (a b : Script) := sig a fun _ => b
def jointly (x p q : Script) := piT x fun t => prod (app p t) (app q t)
def apart (x p q : Script) := prod (piT x (app p)) (piT x (app q))
def divide (x p q : Script) := lam (jointly x p q) fun h =>
  pair (apart x p q) (lam x fun t => fst (app h t)) (lam x fun t => snd (app h t))
def zipPair (x p q : Script) := lam (apart x p q) fun z => lam x fun t =>
  pair (prod (app p t) (app q t)) (app (fst z) t) (app (snd z) t)

def pairPath (i : Nat) (a b x y u v e h : Script) :=
  let s := prod a b
  joinPath i s (pair s x u) (pair s y u) (pair s y v)
    (ap (lam a fun t => pair s t u) e) (ap (lam b fun t => pair s y t) h)

def prodEta (a b z : Script) :=
  let s := prod a b
  split z (lam s fun w => path (pair s (fst w) (snd w)) w)
    (lam a fun x => lam b fun y => refl (pair s x y))

def divideType (i j : Nat) := piT (U i) fun x => piT (arr x (U j)) fun p =>
  piT (arr x (U i)) fun q => equiv (jointly x p q) (apart x p q)

def divideInputs (i j : Nat) := arr (qinvType i) (arr (extType i) (divideType i j))

def divideBody (i j : Nat) := lam (qinvType i) fun convert => lam (extType i) fun ext =>
  lam (U i) fun x => lam (arr x (U j)) fun p => lam (arr x (U i)) fun q =>
  let a := jointly x p q
  let b := apart x p q
  let f := divide x p q
  let g := zipPair x p q
  let l := lam a fun h =>
    let e := app (app ext x) (lam x fun t => prod (app p t) (app q t))
    app (app (app e (app g (app f h))) h)
      (lam x fun t => prodEta (app p t) (app q t) (app h t))
  let r := lam b fun z => split z (lam b fun w => path (app f (app g w)) w)
    (lam (piT x (app p)) fun u => lam (piT x (app q)) fun v =>
      pairPath i (piT x (app p)) (piT x (app q))
        (lam x (app u)) u (lam x (app v)) v (eta u) (eta v))
  let d := app (app (app (app convert a) b) f) g
  pair (equiv a b) f (app (app d l) r)

theorem divideEqual : Every .empty (divideBody 0 0).read (divideInputs 0 0).read :=
  verified (t := divideBody 0 0) (a := divideInputs 0 0) 80 (by unfold derivable; decide +kernel)

theorem divideMixed : Every .empty (divideBody 1 0).read (divideInputs 1 0).read :=
  verified (t := divideBody 1 0) (a := divideInputs 1 0) 80 (by unfold derivable; decide +kernel)

def divideProof (i j : Nat) :=
  evaluate (shift j (divideBody (i-j) 0).read) (qinvRule i).read (shift i extProof.read)

theorem divideAt (Γ : Env) {i j : Nat} (h : i = j ∨ i = j+1) :
    Judges Γ (divideProof i j) (divideType i j).read := by
  have w : Judges Γ (shift j (divideBody (i-j) 0).read)
      ((qinvType i).read.fn ((extType i).read.fn (divideType i j).read)) := by
    rcases h with h | h
    · subst i
      rw [Nat.sub_self]
      exact divideEqual.closed j Γ
    · subst i
      rw [Nat.add_sub_cancel_left]
      exact divideMixed.closed j Γ
  exact (w.applyFn (qinv Γ i)).applyFn (functionExtensionality Γ i)

end RSTT.FlatParameters.Derivation
