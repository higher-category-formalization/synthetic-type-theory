import FlatParameters.SmallNames

open RSTT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open TT LICS.Mode

namespace SmallFamilyNames
variable {Γ : Env} {x y a f p r : Expr}

example (hx : Judges (Γ.lock flat) x (.univ 0))
    (ha : Judges (Γ.lock flat) a (x.fn (.univ 0)))
    (hp : Judges Γ p (.one .flat (Categories.four x a))) :
    Judges Γ (SmallNames.classify 0 x a p)
      (.one .flat (fiber (x.fn TT.cat) (post x TT.cat TT.objects) a)) :=
  SmallNames.classifyTyped (.inl rfl) hx ha hp

example (hx : Judges (Γ.lock flat) x (.univ 1))
    (ha : Judges (Γ.lock flat) a (x.fn (.univ 0)))
    (hp : Judges Γ p (.one .flat (Categories.four x a))) :
    Judges Γ (SmallNames.classify 1 x a p) (.one .flat (Categories.names x a)) :=
  SmallNames.classifyTyped (.inr rfl) hx ha hp

/-- Compare the name after a change of base with any given name. -/
example (hx : Judges (Γ.lock flat) x (.univ 0))
    (hy : Judges Γ y (.univ 1)) (hf : Judges Γ f (y.fn x))
    (ha : Judges (Γ.lock flat) a (x.fn (.univ 0)))
    (hp : Judges Γ p (.one .flat (Categories.four x a)))
    (hr : Judges Γ r (Categories.names y (after y a f))) :
    ∃ q, Judges Γ q (.two .ident
      (SmallNames.cut x y f a (.one .out (SmallNames.classify 0 x a p))) r) := by
  have k := SmallNames.classifyTyped (.inl rfl) hx ha hp
  have t := SmallNames.cutTyped hx.fromLock hy hf ha.fromLock (Judges.out k)
  have h := FamilyPaths.uniqueTyped (Nat.le_refl 1) hy (hy.after ha.fromLock hf)
  exact ⟨_,Test.applyProp h t hr⟩

end SmallFamilyNames
