import TinyInterval.Relative
import TinyInterval.Classifier.Selection

/-! A relative display of lifts with a freely varying target.
Each vertex of a cube and simplex carries its own label. -/

universe s t u

namespace TinyInterval

open Cell

/-- The 0-coskeleton in the two directions. -/
abbrev labels (α : Type u) : Space.{u} where
  obj P := Vertex P.dim → Fin (P.degree+1) → α
  res f x y i := x (f.cube y) (f.simplex i)
  res_id _ := rfl
  res_comp _ _ _ := rfl

namespace Labels

variable {K : Space.{s}} {X : Space.{t}} {α : Type u}

abbrev point : Cell := ⟨0,0⟩

def vertex (P : Cell) (x : Vertex P.dim) (i : Fin (P.degree+1)) : Hom point P :=
  ⟨fun _ => x, fun _ => i, fun _ => Below.refl x, fun _ => Nat.le_refl _⟩

/-- Extend a function on vertices by restriction in both coordinates. -/
def label (a : X.obj point → α) : Map X (labels α) where
  app P x v i := a (X.res (vertex P v i) x)
  natural f x := by
    funext v i
    rw [X.res_comp]
    rfl

theorem extend (defaultLabel : α) {i : Map K X} (hi : i.Mono)
    (a : Map K (labels α)) : ∃ b : Map X (labels α), b.comp i = a := by
  classical
  let lab (x : X.obj point) :=
    if h : ∃ k, i.app point k = x then a.app point h.choose () 0 else defaultLabel
  have onImage (k : K.obj point) : lab (i.app point k) = a.app point k () 0 := by
    have h : ∃ y, i.app point y = i.app point k := ⟨k,rfl⟩
    simp only [lab, dite_eq_left h, hi point _ _ h.choose_spec]
  refine ⟨label lab, Map.ext ?_⟩
  intro P k
  funext v j
  change lab (X.res (vertex P v j) (i.app P k)) = _
  rw [← i.natural, onImage, a.natural]
  rfl

def target (α : Type u) : Map (power (labels α)) (labels α) where
  app _ x v i := x (v,true) i
  natural _ _ := rfl

def line (a b : Map X (labels α)) : Map X (power (labels α)) where
  app P x v := if v.2 then b.app P x v.1 else a.app P x v.1
  natural f x := by
    funext v
    rw [a.natural, b.natural]
    cases v with | mk y j => cases j <;> rfl

theorem source_line (a b : Map X (labels α)) :
    (Classifier.source _).comp (line a b) = a := rfl

theorem target_line (a b : Map X (labels α)) :
    (target _).comp (line a b) = b := rfl

theorem line_eta (a : Map X (power (labels α))) :
    line ((Classifier.source _).comp a) ((target _).comp a) = a := by
  apply Map.ext
  intro P x
  funext v
  cases v with | mk y j => cases j <;> rfl

/-- The source display extends lifts with their entire prescribed boundary.
The target label at a new vertex is free. -/
theorem source_trivial (defaultLabel : α) :
    Map.Trivial.{s,t} (Classifier.source (labels α)) := by
  intro K X i hi a b e
  obtain ⟨c,h⟩ := extend defaultLabel hi ((target α).comp a)
  refine ⟨line b c, ?_, rfl⟩
  change line (b.comp i) (c.comp i) = _
  rw [← e, h, line_eta]

end Labels

end TinyInterval
