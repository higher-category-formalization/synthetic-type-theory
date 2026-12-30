import Foundation

open RSTT

namespace Tests.Contexts

variable {S : Signature} {T : Theory S} {n : Nat} {Ξ : CubeCtx S n}

-- Pack two equal points. Both the assumption and its converse use the
-- first projection for the older point and the second for the newer one.
example (I : Cube S) :
    Entails T ((Ξ.push I).push I) [.eq (.var 1) (.var 0)] (.eq (.var 0) (.var 1)) ↔
    Entails T (Ξ.push (.prod I I)) [.eq (.fst (.var 0)) (.snd (.var 0))]
      (.eq (.snd (.var 0)) (.fst (.var 0))) :=
  Entails.projectVar_iff (T := T) (Ξ := Ξ) (I := I) (J := I)
    (WF.single (.eq (.var 1) (.var 0))) (.eq (.var 0) (.var 1))

-- Unpacking keeps the projections in the raw formula.
example (I J : Cube S) :
    Entails T (Ξ.push (.prod I J)) [] (.eq (.fst (.var 0)) (.fst (.var 0))) ↔
    Entails T ((Ξ.push I).push J) []
      (.eq (.fst (.pair (.var 1) (.var 0))) (.fst (.pair (.var 1) (.var 0)))) :=
  Entails.pairVars_iff (T := T) (Ξ := Ξ) (I := I) (J := J)
    WF.nil (.eq (.fst (.var 0)) (.fst (.var 0)))

-- Eliminate the terminal variable throughout the sequent.
example :
    Entails T (Ξ.push .unit) [.eq (.var 0) .unit] (.eq .unit (.var 0)) ↔
    Entails T Ξ [.eq .unit .unit] (.eq .unit .unit) :=
  Entails.instUnit_iff (T := T) (Ξ := Ξ)
    (WF.single (.eq (.var 0) .unit)) (.eq .unit (.var 0))

example {I : Cube S} {s : Point S n} (hs : Typed Ξ s I) :
    Entails T Ξ [] .bot ↔ Entails T (Ξ.push I) [] .bot :=
  Entails.weakenPoint_iff (T := T) (Ξ := Ξ) WF.nil .bot hs

open RSTT.Simplicial

private abbrev base := CubeCtx.empty (S := sig)
private abbrev prodCtx := base.push (.prod .unit interval)
private abbrev second : Point sig 1 := .snd (.var 0)

example : second.infer? prodCtx = some interval := rfl
example : (Point.fst second).infer? prodCtx = none := rfl

-- Replace the variable by the pair of fresh variables. Inference must
-- preserve failure just as it preserves the sort of the second projection.
example (p : Point sig 1) :
    (p.subst PSub.pairVars).infer? ((base.push .unit).push interval) =
      p.infer? prodCtx :=
  p.infer?_subst (.pairVars base .unit interval)

end Tests.Contexts
