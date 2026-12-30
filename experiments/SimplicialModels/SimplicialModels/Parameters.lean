import SimplicialModels.Fillers

/-!
# Interpreting an open type together with a displayed family

A parameter u : W → X^K can vary over both W and K. A term of the
shape product of Y(u) is the same as a lift of u through p^K, where
p : E → X presents the open family Y. The square of actual restriction
terms acts on such lifts. Fixed boundary data are retained.
-/
namespace RSTT.Simplicial.Families.Parameters
open Transfer Transfer.Double Extension
universe u v w r s

variable {W : Double.{w}} {V : Double.{r}} {E : Double.{u}} {X : Double.{v}}
  {K : Double.{s}} {p : Hom E X} {d : Hom W (Double.power K X)}

abbrev Sections (p : Hom E X) (d : Hom W (Double.power K X)) := Sec (postAt K p) d

def pack (b : Sec p (uncurry d)) : Sections p d :=
  ⟨curry b.map,(congrArg curry b.lies).trans (curry_uncurry _)⟩

def read (b : Sections p d) : Sec p (uncurry d) := ⟨uncurry b.map,congrArg uncurry b.lies⟩

theorem beta (b : Sec p (uncurry d)) : read (pack b) = b := Sec.ext (uncurry_curry _)

theorem eta (b : Sections p d) : pack (read b) = b := Sec.ext (curry_uncurry _)

theorem natural (b : Sections p d) (f : Hom V W) :
    read (b.pull f) = (read b).pull (over f K) := rfl

noncomputable section

theorem square (p : Hom E X) :
    (postAt (geo horn₂₁) p).comp (interpreted E) =
      (interpreted X).comp (postAt (geo (simplex 2)) p) := by
  rw [interpreted_eq,interpreted_eq]
  rfl

abbrev Full (W X : Double) := Hom W (Double.power (geo (simplex 2)) X)
variable {x : Full W X}

private theorem assoc {A B C D : Double} (f : Hom C D) (g : Hom B C) (h : Hom A B) :
    f.comp (g.comp h) = (f.comp g).comp h := rfl

def act (a : Sections p x) : Sections p ((interpreted X).comp x) :=
  ⟨(interpreted E).comp a.map,by
    rw [assoc, square, ← assoc,a.lies]⟩

theorem act_pull (a : Sections p x) (f : Hom V W) : act (a.pull f) = (act a).pull f := rfl

theorem act_read (a : Sections p x) :
    (read (act a)).map = (read a).map.comp (base W (embed horn₂₁InSimplex)) := by
  change uncurry ((interpreted E).comp a.map) = (uncurry a.map).comp _
  rw [interpreted_eq]
  rfl

def boundaryData (b : Sections p ((interpreted X).comp x)) :
    Sec p ((uncurry x).comp (base W (embed horn₂₁InSimplex))) :=
  ⟨uncurry b.map,by
    exact (read b).lies.trans (congrArg (fun f => uncurry (Hom.comp f x)) (interpreted_eq X))⟩

abbrev RelativeFill (b : Sections p ((interpreted X).comp x)) :=
  Term (i := embed horn₂₁InSimplex) (a := uncurry x) (boundaryData b)

variable {b : Sections p ((interpreted X).comp x)}

/-- Comparison for a specified underlying triangle and a fixed horn of lifts. -/
theorem criterion (f : Full W E) :
    (display (embed horn₂₁InSimplex) p).comp f =
      name (i := embed horn₂₁InSimplex) (a := uncurry x) (boundaryData b) ↔
      (postAt (geo (simplex 2)) p).comp f = x ∧ (interpreted E).comp f = b.map := by
  rw [classify, interpreted_eq E]
  change uncurry ((postAt (geo (simplex 2)) p).comp f) = uncurry x ∧
    uncurry ((rs55 E).comp f) = uncurry b.map ↔ _
  exact ⟨fun h => ⟨uncurry_inj h.1,uncurry_inj h.2⟩,
    fun h => ⟨congrArg uncurry h.1,congrArg uncurry h.2⟩⟩

def fromSection (a : Sections p x) (h : act a = b) : RelativeFill b :=
  ⟨a.map,(criterion _).mpr ⟨a.lies,congrArg Sec.map h⟩⟩

def toSection (t : RelativeFill b) : Sections p x :=
  ⟨t.map, ((criterion _).mp t.lies).1⟩

theorem onHorn (t : RelativeFill b) : act (toSection t) = b :=
  Sec.ext (((criterion _).mp t.lies).2)

theorem compare (b : Sections p ((interpreted X).comp x)) :
    Nonempty (RelativeFill b) ↔ ∃ a : Sections p x, act a = b :=
  ⟨fun ⟨t⟩ => ⟨toSection t,onHorn t⟩, fun ⟨a,h⟩ => ⟨fromSection a h⟩⟩

end
end RSTT.Simplicial.Families.Parameters
