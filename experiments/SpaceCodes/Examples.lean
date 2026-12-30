import FlatParameters.Classification

open RSTT RSTT.TT RSTT.FlatParameters RSTT.FlatParameters.Space
variable {Γ : Env} {x f h : Expr}

example : Judges Γ (TT.spaces 0) (.univ 1) := Space.universeTyped Γ
example : Judges Γ unique (.bind .pi (.univ 0) (Test.prop (FlatParameters.transpose (.univ 0) raw))) :=
  Space.subtype Γ

example : Judges Γ decodeCovariance (covariant (TT.spaces 0) (TT.points 0)) :=
  decoder Γ

example (hx : Judges Γ x (.univ 1)) (hf : Judges Γ f (x.fn (TT.spaces 0))) :
    Judges Γ (restrict x f decodeCovariance) (covariant x (after x (TT.points 0) f)) :=
  restricted hx hf (decodeTyped _) (decoder _)

example (hx : Judges Γ x (.univ 1)) (hh : Judges Γ h (x.fn (.univ 0))) :
    Judges Γ (uniqueName x h) (Test.prop (fiber (x.fn (TT.spaces 0))
      (post x (TT.spaces 0) (TT.points 0)) h)) := uniqueNameTyped hx hh

example (hx : Judges (Γ.lock .flat) x (.univ 1))
    (hh : Judges (Γ.lock .flat) h (x.fn (.univ 0))) :
    Judges Γ (classify x h) (equivType (.one .flat (names x h)) (.one .flat (covariant x h))) :=
  classifyTyped hx hh

example (hx : Judges (Γ.lock .flat) x (.univ 1)) :
    Judges Γ (universal x)
      (FlatParameters.invertible (.one .flat (x.fn (TT.spaces 0)))
        (.one .flat (Display.total (x.fn (.univ 0)) (property x))) (.one .mapFlat (assign x))) :=
  universalTyped hx

example (s : Sub) : sub s (classifyMap x) = classifyMap (sub s x) := sub_classifyMap _ _

example : Conv (twice (Space.underlying x) (assign x) f)
    (.two .app (post x (TT.spaces 0) (TT.points 0)) f) := assignBeta _ _

example : Judges .empty proof16 (FlatPi.pi (.univ 1) (comparisonType (.var 0))) :=
  universalFamily _

#print axioms RSTT.FlatParameters.Space.decoder
#print axioms RSTT.FlatParameters.Space.universalFamily
