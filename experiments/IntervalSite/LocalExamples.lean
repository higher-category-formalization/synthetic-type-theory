import TriangulatedModel.ThickRelative
open CategoryTheory Opposite HomotopicalAlgebra HigherToposTheory MonoidalClosed
open RSTT.IntervalSite TinyInterval.Derived
open scoped Simplicial TinyInterval.Derived SSet.modelCategoryQuillen

universe u
noncomputable section
attribute [local instance] kanQuillenModelCategory

variable {X Z : Spaces.{u}} {P : Object}

example {f g : Value P} (h : f.base = g.base) (x : X ⟶ represented P)
    (l : ComparisonLocal Z) : WeakEquivalence ((pre ((equation f g).inclusion x)).app Z) :=
  Test.weak _ _ (equation_covered h) l

example (f : Value (next P)) (x : X ⟶ represented (next P)) (l : Local Z) :
    Function.Bijective (fun g : X ⟶ Z => (estimate f).inclusion x ≫ g) :=
  strict_unary f x l

example (F : represented P ⟶ shift.obj interval) (a : X ⟶ represented P)
    (i : X ⟶ interval) (D : Simplices.{u}) :
    WeakEquivalence ((pre (witness F a i)).app (fromChains.obj D)) :=
  local_application F a i (fromChains_local D)

example (x : X ⟶ represented Square) (h : ComparisonLocal Z) :
    (¬(estimate spike).holds (𝟙 Square)) ∧
    WeakEquivalence ((pre ((estimate spike).inclusion x)).app Z) :=
  ⟨strict_failure,local_unary spike x h⟩

example (x : X ⟶ represented Square) (h : ComparisonLocal Z) :
    WeakEquivalence ((pre ((equation spike ⊥).inclusion x)).app Z) :=
  Test.weak _ _ (equation_covered (f := spike) (g := ⊥) rfl) h

example {A B : Simplices.{u}} (p : A ⟶ B) (F : represented P ⟶ shift.obj interval)
    (a : X ⟶ represented P) (i : X ⟶ interval) :
    Sections.Stable (fromChains.map p) (witness F a i) :=
  Sections.unary (Sections.right_local p) F a i

example {A B K : Spaces.{u}} {p : A ⟶ B} (h : Sections.Local p)
    (F : represented P ⟶ shift.obj interval) (a : X ⟶ represented P)
    (i : X ⟶ interval) (b : K ⟶ (ihom X).obj B) :
    WeakEquivalence (Sections.restrict p (witness F a i) b _ rfl) :=
  Sections.unary h F a i b _ rfl
