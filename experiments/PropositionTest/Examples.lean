import FlatParameters

/-! Clients of the single flat test and of the interval comparison. -/
namespace RSTT.FlatParameters.PropositionTests
open TT LICS.Mode
variable {Γ : Env} {a b y p c e t u v : Expr} {i j : Nat}

example (ha : Judges Γ a (.univ i)) (hb : Judges Γ b (.univ j))
    (he : Judges Γ e (equivType a b)) (hc : Judges Γ c (Test.prop b)) :
    Judges Γ (Test.pull i j a e c) (Test.prop a) :=
  Test.pullTyped ha hb he hc

example (ha : Judges (Γ.lock flat) a (.univ i))
    (hc : Judges (Γ.lock flat) c (Test.prop a)) :
    Judges Γ (Test.flatProof a c) (Test.prop (.one .flat a)) :=
  Test.flatProp ha hc

example (hy : Judges (Γ.lock flat) y (.univ i)) (hp : Judges (Γ.lock flat) p (y.fn (.univ j)))
    (hc : Judges Γ c (Test.prop (.one .flat
      (Display.sections (Test.space y p) p (Test.index y p))))) :
    Judges Γ (Test.result i j y p c)
      (.bind .pi y (Test.prop (.two .app (p.wk 0) (.var 0)))) :=
  Test.resultTyped hy hp hc

-- Neither the index t nor the endpoints u and v need a lock.
example (hy : Judges (Γ.lock flat) y (.univ i)) (hp : Judges (Γ.lock flat) p (y.fn (.univ j)))
    (hc : Judges Γ c (Test.test y p)) (ht : Judges Γ t y)
    (hu : Judges Γ u (.two .app p t)) (hv : Judges Γ v (.two .app p t)) :
    Judges Γ (Test.atTriple i j y p c t u v) (.two .ident u v) :=
  Test.atTripleTyped hy hp hc ht hu hv

example (hy : Judges (Γ.lock flat) y (.univ i))
    (hp : Judges (Γ.lock flat) p (y.power.fn (.univ i)))
    (hc : Judges (Γ.lock flat) c (Test.pointwise y.power p)) :
    Judges Γ (Test.predicateProof i y p c)
      (Test.pointwise y (.bind .lam y (transpose y (Display.eval p)))) :=
  Test.predicateProp hy hp hc

end RSTT.FlatParameters.PropositionTests

namespace RSTT.FlatParameters.PropositionTests
open TT LICS.Mode
variable {Γ : Env} {y p c : Expr} {i n : Nat}

example (hy : Judges (Γ.lock flat) y (.univ i))
    (hp : Judges (Γ.lock flat) p ((Transpose.cubes n y).fn (.univ i)))
    (hc : Judges (Γ.lock flat) c (Test.pointwise (Transpose.cubes n y) p)) :
    Judges Γ (Test.uniform i n y p c) (Test.pointwise y (Transpose.iterated n y p)) :=
  Test.uniformTyped n hy hp hc

example (hy : Judges (Γ.lock flat) y (.univ (i+1)))
    (hp : Judges (Γ.lock flat) p (y.power.fn (.univ i)))
    (hc : Judges (Γ.lock flat) c (Test.pointwise y.power p)) :
    Judges Γ (Mixed.predicateProof i y p c)
      (Test.pointwise y (.bind .lam y (transpose y (Display.eval p)))) :=
  Mixed.predicateProp hy hp hc

example (hy : Judges (Γ.lock flat) y (.univ (i+1)))
    (hp : Judges (Γ.lock flat) p ((Transpose.cubes (n+1) y).fn (.univ i)))
    (hc : Judges (Γ.lock flat) c (Test.pointwise (Transpose.cubes (n+1) y) p)) :
    Judges Γ (Mixed.propTerm i n y p c)
      (Test.pointwise y (Transpose.iterated (n+1) y p)) :=
  Mixed.propTermTyped n hy hp hc

example (s : Sub) :
    sub s (Mixed.propTerm i n y p c) =
      Mixed.propTerm i n (sub s y) (sub s p) (sub s c) :=
  Mixed.sub_propTerm s i n y p c

end RSTT.FlatParameters.PropositionTests

namespace RSTT.FlatParameters.PropositionTests
open TT LICS.Mode Transpose
variable {Γ : Env} {x h f : Expr} {i n : Nat}

-- Literal Σ code with contractible path spaces.
example :
    Judges Γ (.bind .sigma (.univ i)
      (.bind .pi (.var 0) (.bind .pi (.var 1) (contraction (.two .ident (.var 1) (.var 0))))))
      (.univ (i+1)) :=
  HProp.codeTyped Γ i

-- The level is unchanged at dimension zero.
example (hx : Judges (Γ.lock flat) x (.univ (i+1)))
    (hf : Judges (Γ.lock flat) f ((Expr.univ i).fn (HProp.code i))) :
    Judges Γ (HProp.abstractNames i 0 x (.univ i) f)
      (HProp.allNames 0 x (.univ i) f f) :=
  (HProp.lemma10 0 hx hf).2

example (hx : Judges (Γ.lock flat) x (.univ (i+1)))
    (hf : Judges (Γ.lock flat) f (((Expr.univ i).power).fn (HProp.code i))) :
    Judges (Γ.lock flat) (HProp.small i 1 (.univ i) f)
      ((Expr.univ i).fn (HProp.code (i+1))) :=
  (HProp.lemma10 1 hx hf).1

example (hx : Judges (Γ.lock flat) x (.univ (i+1)))
    (hf : Judges (Γ.lock flat) f ((cubes n (.univ i)).fn (HProp.code (i+1)))) :
    Judges Γ (HProp.abstractCommon (i+1) n x (.univ i) f)
      (HProp.allNames n x (.univ i) f (HProp.lifted (i+1) n (.univ i) f)) :=
  (HProp.commonLemma10 n hx hf).2

-- Both sides of computation at a flat name have the specified type.
example (hx : Judges (Γ.lock flat) x (.univ (i+1)))
    (hf : Judges (Γ.lock flat) f ((cubes n (.univ i)).fn (HProp.code i)))
    (hh : Judges (Γ.lock flat) h (x.fn (.univ i))) :
    let g := HProp.small i n (.univ i) f
    let z := FlatPi.app (HProp.abstractNames i n x (.univ i) f) h
    let t := HProp.smallComparison i n x (.univ i) f h
    let e := equivType
      (.one .flat (.bind .pi x (.one .fst (.two .app (g.wk 0) (Display.eval h)))))
      (.one .flat (.bind .pi (cubes n x)
        (.one .fst (.two .app (f.wk 0) (Display.eval (act n x h))))))
    Judges Γ z e ∧ Conv z t ∧ Judges Γ t e := by
  obtain ⟨hg,hz⟩ := HProp.lemma10 n hx hf
  exact ⟨HProp.specialize hx n hf hg hz hh, HProp.nameBeta _ _ _ _ _ _,
    (HProp.lemma10At n hf).2 hx hh⟩

example (s : Sub) : sub s (HProp.abstractNames i n x (.univ i) f) =
    HProp.abstractNames i n (sub s x) (.univ i) (sub s f) :=
  HProp.sub_abstractNames _ _ _ _ _ _

end RSTT.FlatParameters.PropositionTests
