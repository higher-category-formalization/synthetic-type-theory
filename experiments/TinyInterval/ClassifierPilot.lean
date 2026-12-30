import TinyInterval

/-! Recover a choice of local lifts over arbitrary parameter objects from
a classifying map, without the extra geometry for global cocartesianness. -/

namespace TinyInterval.Pilot

open Classifier

universe u v w t

theorem local_selection {X : Space.{u}} {U : Space.{v}} {E : Space.{w}} {T : Space.{t}}
    (p : Map E U) (fiber : Test U) (F : Map X (Cat p fiber))
    (b : Map T (power X)) (a : Map T E)
    (origin : p.comp a = ((catTest p fiber).forget.comp F).comp ((source X).comp b)) :
    Unique (Selection p (locally p) ((catTest p fiber).forget.comp F) b a) := by
  have h := (cat_section p fiber _).mp ((catTest p fiber).decode F).property
  exact h.2.2.selection b a origin

end TinyInterval.Pilot
