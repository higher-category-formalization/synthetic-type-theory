import ModalSTT.Pi

/-! Coherence for two consecutive locks. Before reindexing a type one
has to undo the extra quotient of an already locked context. -/
open CategoryTheory Limits HomotopicalAlgebra MorphismProperty
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Modal.Resolved
open RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Double
open RSTT.Simplicial.Transfer.Reedy RSTT.Simplicial.Families RSTT.Simplicial.Split
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4800

namespace Lock
variable {X Y : Double.{u}}

theorem restrict_id {n} (z : Quot (Joined X n)) : restrict (.id n) z = z :=
  Quot.inductionOn z fun x => congrArg (cls (X := X)) (X.id x)

def join (X : Double.{u}) : Hom (Q (Q X)) (Q X) where
  app := Quot.lift id (by
    intro a b h
    cases h
    rfl)
  nat := by
    intro k l m n i j z
    exact Quot.inductionOn z fun _ => rfl

@[simp] theorem join_key (X : Double.{u}) : (join X).comp (key (Q X)) = .id _ :=
  Hom.ext fun z => restrict_id z

@[simp] theorem key_join (X : Double.{u}) : (key (Q X)).comp (join X) = .id _ :=
  Hom.ext fun z => Quot.inductionOn z fun x => congrArg (cls (X := Q X)) (restrict_id x)

theorem key_action (X : Double.{u}) : action (key X) = key (Q X) := by
  apply Hom.ext; intro m n z
  refine Quot.inductionOn z fun x => congrArg (cls (X := Q X)) ?_
  have e : Transfer.Arrow.vertex (n := 0) 0 = .id 0 :=
    Transfer.Arrow.ext fun _ => (show ∀ i j : Fin 1, i = j by decide) _ _
  change cls (X := X) (X.pull (.vertex 0) (.id n) x) = restrict (.id n) (cls (X := X) x)
  rw [e]; rfl

theorem join_natural (g : Hom X Y) :
    (join Y).comp (action (action g)) = (action g).comp (join X) :=
  Hom.ext fun z => Quot.inductionOn z fun _ => rfl

theorem join_assoc (X : Double.{u}) :
    (join X).comp (join (Q X)) = (join X).comp (action (join X)) :=
  Hom.ext fun z => Quot.inductionOn z fun _ => rfl

end Lock

variable {X Y Z B E : Double.{u}} {p : Hom E B}

open Lock Rules

theorem abstractFlat_pull (A : Ty (Q X)) (C : Ty (domain A)) (t : C.Value) (g : Hom Y X) :
    (abstractFlat (A.pull (action g)) (C.pull (lifted A g))
       (t.pull (lifted A g))).map = (abstractFlat A C t).map.comp g := by
  suffices ∀ {E B : Double.{u}} (p : Hom E B) (a : Hom X B) (b : Hom Y B) (e : b = a.comp g)
      (V : Ty (Sec.context p a)) (s : V.Value),
      (lam (s.pull (liftAlong p g e))).map = (lam s).map.comp g from
    this _ _ _ (ascend_pull A.name g) C t
  intro E B p a b e V s
  subst b
  exact lam_natural s g

theorem annotate_graph (A : Ty (Q X)) (t : A.Value) (g : Hom Y X) :
    (lifted A g).comp (graph (annotate (t.pull (action g)))) = (graph (annotate t)).comp g :=
  Hom.ext fun x => Subtype.ext (Prod.ext rfl (Hom.at (annotate_pull t g) x))


end
end RSTT.Simplicial.DirectedUniverse.Modal.Resolved
