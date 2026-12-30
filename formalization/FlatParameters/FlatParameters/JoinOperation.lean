import FlatParameters.JoinBoundary

/-! Apply the universal restriction at the projections of P × Q. -/
namespace RSTT.FlatParameters.Derivation.Disjunction
open TT TT.Form TT.Induction
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

def join (p q : Form) := binary .pushout (first p q) (second p q)
def inl (p q : Form) := binary .left (first p q) (second p q)
def inr (p q : Form) := binary .right (first p q) (second p q)
def glueAt (s p q : Form) := Push.along s (Form.prod p q) p q (first p q) (second p q)

def inductionType (i : Nat) := all (pushout i) fun s =>
  all (U i) fun p => all (U i) fun q =>
    extend i p q (join p q) (inl p q) (inr p q) (glueAt s p q)

def abstractType (i : Nat) := span i all fun p q t l r g =>
  arr (rule i p q t l r g) (extend i p q t l r g)
def abstractInduction (i : Nat) :=
  lam (boundariesType i) fun f => lam (curriedType i) fun k =>
  span i lam fun p q t l r g => lam (rule i p q t l r g) fun h =>
    app (six k p q t l r g) (app (six f p q t l r g) h)

def abstractInputs (i : Nat) := arr (boundariesType i) (arr (curriedType i) (abstractType i))
theorem abstractChecked : Every .empty (abstractInduction 0 0) (abstractInputs 0 0) :=
  validate (by unfold accepts; decide +kernel)

def abstractProof := evaluate (abstractInduction 0 0) (readBoundaries 0 0) curried
theorem abstractTyped : Every .empty abstractProof (abstractType 0 0) :=
  (abstractChecked.app readChecked).app curriedChecked

def specialize (i : Nat) :=
  lam (abstractType i) fun k =>
  lam (pushout i) fun s => lam (U i) fun p => lam (U i) fun q =>
  let h := Push.applied s (Form.prod p q) p q (first p q) (second p q)
  app (six k p q (join p q) (inl p q) (inr p q) (fst h)) (snd h)

def specializeType (i : Nat) := arr (abstractType i) (inductionType i)
theorem specializeChecked : Every .empty (specialize 0 0) (specializeType 0 0) :=
  validate (by unfold accepts; decide +kernel)

def inductionProof := Expr.two .app (specialize 0 0) abstractProof
theorem inductionChecked : Every .empty inductionProof (inductionType 0 0) :=
  specializeChecked.app abstractTyped

end RSTT.FlatParameters.Derivation.Disjunction
