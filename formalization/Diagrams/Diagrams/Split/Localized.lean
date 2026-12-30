import Diagrams.Split.Cones

/-!
# Extension along a named family

The fibration over the family name can be trivial even when the display
over the local universe is not. Transfer a lifting problem to this pullback.
-/
namespace RSTT.Simplicial.Split
open Transfer Double Families Families.Extension
universe u
variable {B E W X Y : Double.{u}} {K L : Double.{0}}
  {p : Hom E B} {i : Hom K L} {a : Hom (prod W L) B}

def namedBoundary (b : Sec p (a.comp (base W i))) :
    Sec (Sec.drop p a) ((Hom.id _).comp (base W i)) :=
  ⟨Sec.extend (base W i) b,rfl⟩

theorem localized {j : Hom Y X} (b : Sec p (a.comp (base W i)))
    (h : Lifts j (display i (Sec.drop p a))) :
    Lifts j (Sec.drop (display i p) (name b)) := by
  intro t g e
  let r := (Sec.var (display i p) (name b)).map.comp t
  have hr : (display i p).comp r = name (i := i) (a := a.comp (over (g.comp j) L))
      (b.pull (over (g.comp j) K)) := by
    rw [Extension.name_pull,← show (Sec.drop (display i p) (name b)).comp t = g.comp j from e]
    exact ((Sec.var _ _).pull t).lies
  obtain ⟨h₀,h₁⟩ := (classify r).mp hr
  let f := Sec.extend (over (g.comp j) L) (p := p) (a := a) ⟨uncurry r,h₀⟩
  have hf : (display i (Sec.drop p a)).comp (curry f) =
      (name (i := i) (a := .id _) (namedBoundary b)).comp (g.comp j) := by
    rw [← Extension.name_pull]
    apply (classify _).mpr
    rw [uncurry_curry]
    exact ⟨rfl, Hom.ext fun z => Subtype.ext (Prod.ext rfl (Hom.at h₁ z))⟩
  obtain ⟨z,hz,hz'⟩ := h (curry f) ((name (i := i) (a := .id _) (namedBoundary b)).comp g) hf
  rw [← Extension.name_pull] at hz'
  obtain ⟨s,d⟩ := (classify z).mp hz'
  let v := (Sec.var p a).map
  have hv : (display i p).comp ((postAt L v).comp z) = (name b).comp g := by
    rw [← Extension.name_pull]
    apply (classify _).mpr
    refine ⟨?_,congrArg v.comp d⟩
    exact ((Sec.var p a).pull (uncurry z)).lies.trans (congrArg a.comp s)
  refine ⟨Sec.extend g ⟨_,hv⟩,?_,rfl⟩
  have h' : ((postAt L v).comp z).comp j = r :=
    (congrArg (postAt L v).comp hz).trans (curry_uncurry r)
  exact Hom.ext fun x => Subtype.ext (Prod.ext (Hom.at e.symm x) (Hom.at h' x))

end RSTT.Simplicial.Split
