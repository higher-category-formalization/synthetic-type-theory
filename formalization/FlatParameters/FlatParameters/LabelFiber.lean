import FlatParameters.SpaceCode

/-! The type of names includes a path of functions to the given
family. The comparison keeps the full fiber and the specified decoder. -/
namespace RSTT.FlatParameters.Space
open TT
variable {Γ : Env} {x h : Expr}

def codes := TT.spaces 0
def decode := TT.points 0
def names (x h : Expr) := fiber (x.fn codes) (post x codes decode) h
def witnesses (x h : Expr) := Display.sections x amazing h

def presented (x h : Expr) :=
  let a := Display.total universe₀ amazing
  let f := Display.fst universe₀ amazing
  fiber (x.fn a) (post x a f) h

theorem presentation (x h : Expr) : Conv (presented x h) (names x h) := by
  have u : Conv (Display.fst universe₀ amazing) decode := .bind codeConversion (.refl _)
  have e := convFeed codeConversion u (fiber ((shift2 x).fn (.var 1))
    (post (shift2 x) (.var 1) (.var 0)) (shift2 h))
  simp only [sub_fiber,sub_fn,sub_post,sub,feed1,feed0,feed2] at e
  exact e

def comparison (x h : Expr) :=
  let a := Display.total universe₀ amazing
  let f := Display.fst universe₀ amazing
  let l := Display.indexed x universe₀ amazing h
  let e := Transpose.atParameters 1 x a universe₀ f h
  Equiv.compose 1 1 (presented x h) l (witnesses x h)
    (Equiv.symm 1 1 l (presented x h) e)
    (Display.comparison 1 x universe₀ amazing h)

section
variable (hx : Judges Γ x (.univ 1)) (hh : Judges Γ h (x.fn universe₀))
include hx hh

theorem namesTyped : Judges Γ (names x h) (.univ 1) :=
  fiberTyped (hx.fn (universeTyped Γ)) (hx.fn (.typeU 0))
    (hx.post (universeTyped Γ) (decodeTyped Γ)) hh

theorem witnessesTyped : Judges Γ (witnesses x h) (.univ 1) :=
  Display.sectionsTyped hx (amazingTyped Γ) hh

theorem comparisonTyped :
    Judges Γ (comparison x h) (equivType (names x h) (witnesses x h)) := by
  have a := Display.totalTyped (.typeU 0) (amazingTyped Γ)
  have f := Display.fstTyped (.typeU 0) (amazingTyped Γ)
  have q := Transpose.atParametersTyped hx a (.typeU 0) f hh
  have r := Display.indexedComparison hx (.typeU 0) (amazingTyped Γ) hh
  have u := Display.indexedTyped hx (.typeU 0) (amazingTyped Γ) hh
  have v := fiberTyped (hx.fn a) (hx.fn (.typeU 0)) (hx.post a f) hh
  have e := Equiv.composeTyped v u (witnessesTyped hx hh) (Equiv.symmTyped u v q) r
  exact e.conv (equivTyped (namesTyped hx hh) (witnessesTyped hx hh))
    (equivCongr (presentation x h) (.refl _))

end
end RSTT.FlatParameters.Space
