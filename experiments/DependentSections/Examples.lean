import FlatParameters.Happly

open RSTT.TT RSTT.FlatParameters RSTT.FlatParameters.Derivation

-- Arbitrary ambient contexts and universe offsets.
example (Γ : Env) (i : Nat) :
    Judges Γ (shift i extProof.read) (extType i).read :=
  functionExtensionality Γ i

example (Γ : Env) (i : Nat) :
    Judges Γ (shift i weakProof.read) (weakType i).read :=
  weakExtensionality Γ i

example (Γ : Env) (i : Nat) :
    Judges Γ (shift i postProof.read) (postType i).read := postTyped.closed i Γ

-- The same script variable can be used as a tiny parameter only under
-- the flat annotation. No free universe lifting of base constants.
example : (search 12 (.snoc .empty .flat (.univ 1)) (.one .repr (.var 0))).isSome = true := rfl
example : (search 12 (.bind .empty (.univ 1)) (.one .repr (.var 0))).isSome = false := rfl
example : (search 12 .empty (.basic .interval)).isSome = false := rfl
example : (search 12 .empty (.one .eta (.univ 0))).isSome = false := rfl
example : (search 12 .empty (.one .eta (.bind .lam (.univ 0) (.var 0)))).isSome = true := rfl
example : (search 12 .empty (.two .ua (.univ 0) (.univ 1))).isSome = false := rfl

#print axioms RSTT.FlatParameters.Derivation.functionExtensionality
#print axioms RSTT.FlatParameters.Derivation.weakExtensionality

example (Γ : Env) (i : Nat) :
    Judges Γ (shift i strongProof.read) (strongType i).read :=
  happlyEquivalence Γ i

open Script in
example (i : Nat) (s : Sub) :
    Conv (sub s ((app (app (happly i (free 0) (free 1) (free 2) (free 2))
      (refl (free 2))) (free 3)) 4).raw)
      (.one .refl (.two .app (s 1) (s 0))) :=
  (happlyRefl i).subst s
