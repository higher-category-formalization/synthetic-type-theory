import FlatParameters.UnaryOrigin

open RSTT RSTT.FlatParameters RSTT.FlatParameters.Derivation.GluingHorn
open RSTT.FlatParameters.Probes RSTT.TT
open TT.Form
namespace Usage

example (Γ : Env) : Judges Γ Unary.base (.univ 1) := Unary.baseTyped Γ
example (Γ : Env) : Judges Γ Unary.law (Unary.base.fn (.univ 0)) := Unary.lawTyped Γ

-- These are ordinary coordinates following a single flat cube parameter.
example (Γ : Env) :
    Unary.context Γ 2 = (((Γ.lock .flat).snoc .flat (Transpose.cubes 2 Unary.base)).bind
      (I 0)).bind (I 0) := rfl
example (Γ : Env) : Judges (Unary.context Γ 2) (Unary.testPoint 2) (.univ 0) :=
  Unary.testPointTyped Γ 2

-- The face choice covers the entire cube, not each point separately.
example {Γ : Env} {q : Expr}
    (hq : Judges (Γ.lock .flat) q (Transpose.cubes 3 Comparison.V)) :
    ∃ w, Judges (Γ.lock .flat) w (Comparison.uniform 3 q) := Comparison.uniformFace 3 hq

example {Γ : Env} {q : Expr} (units : Comparison.Units Γ)
    (tests : Comparison.Tests units Triangle.shape)
    (hq : Judges (Γ.lock .flat) q (Triangle.shape.fn Comparison.B)) :
    Comparison.Uniformly Γ 2 (.two .app (Transpose.act 2 Triangle.shape q) Triangle.ordering) :=
  Comparison.sortedSquare units tests hq

example : Comparison.flatUnary =
    FlatPi.pi (arr I I 0)
      (all I (fun j => twoBounds meet j (app (free 0) j) (app (free 0) hi)) 1) := rfl

example {Γ : Env} (units : Comparison.Units (Γ.snoc .flat Comparison.endomaps))
    (tests : Comparison.Tests units Triangle.shape) :
    ∃ z, Judges Γ z Comparison.flatUnary :=
  Comparison.forFlatMaps units tests

-- An ordinary interval map is unavailable under the flat lock.
example {Γ : Env} {t : Expr} :
    ¬ Judges ((Γ.bind Comparison.endomaps).lock .flat) (.var 0) t := by
  intro h
  have e := h.access rfl
  exact (by decide : ¬ LICS.Mode.Cell LICS.Mode.plain .flat)
    (Env.use_zero.mp (show (Γ.bind Comparison.endomaps).use 0 .flat from e))

example {Γ : Env} (units : Comparison.Units (Unary.fresh Γ 0))
    (tests : Comparison.Tests units Triangle.shape) (h : Comparison.positive Γ) :
    ∀ n, ∃ t, Judges Γ t (Detection.projectionTest n Unary.base Unary.law) := by
  intro n
  obtain ⟨z,hz⟩ := Unary.fromCubes ((Comparison.remaining units tests).2 h) n
  exact ⟨_, Unary.testTyped n hz⟩

example {Γ : Env} {p : Expr}
    (sep : Detection.SeparatesAt 1 (fun Δ a => ∃ t, Judges Δ t a))
    (units : Comparison.Units (Unary.fresh Γ 0)) (tests : Comparison.Tests units Triangle.shape)
    (h : Comparison.positive Γ) (hp : Judges Γ p TT.cat) :
    ∃ t, Judges Γ t
      (Categories.inner (Directed.product (.one .fst p)) (Directed.familyOn (.one .fst p))) :=
  Comparison.gluingFromPositive sep units tests h hp
end Usage
