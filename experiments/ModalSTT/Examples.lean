import ModalUniverses

/-! Examples for downstream clients. Keep model data out of the
syntax test and pass the presentation level explicitly in geometry. -/
namespace ModalExamples
open RSTT.ModalSTT

example {th : ModalTheory} {g a : Raw}
    (hg : Derives th (.c g)) (ha : Derives th (.t (.lock g) a)) :
    Derives th (.m (.ext g (.box g a)) (.target g a) (.extract g a)) :=
  .extract hg ha

example {th ψ : ModalTheory} {σ : Nat → Raw}
    (s : Interprets th ψ σ) {g a : Raw}
    (hg : Derives th (.c g)) (ha : Derives th (.t (.lock g) a)) :
    Derives ψ (.m (.ext (Raw.subst σ g) (.box (Raw.subst σ g) (Raw.subst σ a)))
      (.target (Raw.subst σ g) (Raw.subst σ a)) (.extract (Raw.subst σ g) (Raw.subst σ a))) :=
  (Derives.extract hg ha).instantiate s

open RSTT.Simplicial RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Reedy
open DirectedUniverse.Modal.Resolved
open World.CodesModel
open RSTT.Simplicial.Split
universe u

example (X : Double.{u}) (h : Fib (terminalMap X)) :
    Levelwise (World.actual X h) ↔ RSTT.FlatCriterion.INull X :=
  World.absolute X h

example (f : World.Val poly.{u}) : Nonempty (TypeOver.identity poly f identityOp).Value :=
  equality f

example (G : World.{u+1}) (a : Double.Hom G.obj UniverseExtension.Codes.U.{u})
    (h : LeanFormalizations.CompleteSegalSpaces.IsReedyLeftFibration
      (map (UniverseExtension.Codes.el a).projection)) :
    ∃! b : Double.Hom G.obj DirectedUniverse.Spaces.{u}, DirectedUniverse.embed.comp b = a :=
  (factor G a).mp h

example (f : World.Val poly.{u}) (k : World.Val atLast.{u}) :
    World.Models RSTT.ModalSTT.Universe.Generic (env f k) :=
  typed_square f k

example : Nonempty Varying.equalityType.{u}.Value := Varying.lemma72

example : Nonempty (TypeOver.contractible poly.{u}).Value := Varying.contractible

section Dependent
open World.AtPoint World.Detection
variable (G : World.{u}) (T : World.Fam G.lock)

example : Nonempty (implication (World.AtPoint.criterion (G:=G) T) (iNull (T.pull G.unit))).Value :=
  World.Detection.forward (G:=G) T

example : Nonempty (implication (iNull (T.pull G.unit)) (World.AtPoint.criterion (G:=G) T)).Value :=
  World.Detection.backward (G:=G) T

example (D : World.{u}) (q : World.Arr D G) :
    Nonempty ((World.AtPoint.criterion (G:=G) T).pull q).Value ↔
    Nonempty ((iNull (T.pull G.unit)).pull q).Value :=
  World.Detection.detects (D:=D) (G:=G) T q

example :
    Nonempty (Parameter.equivalent (criterion (G:=G) T) (iNull (T.pull G.unit))
      (toLines (G:=G) T)).Value :=
  toLines_equiv (G:=G) T

example {ρ : Nat → World.Value.{u}} {g a : Raw}
    (hg : World.eval ρ g = .c G) (ha : World.eval ρ a = .t G.lock T) :
    World.eval ρ (Raw.extract g a) = .m (G.extend (G.boxTy T)) (G.motive T) (G.counit T) ∧
    (Nonempty (World.AtPoint.criterion (G:=G) T).Value ↔
      LeanFormalizations.CompleteSegalSpaces.IsReedyLeftFibration
        (map (T.pull G.unit).projection)) :=
  ⟨World.eval_extract G T hg ha, World.Relative.left (G:=G) T⟩

end Dependent

section Codes
open UniverseExtension World.Detection Double

-- Refine at the locked substitution itself. Transport is available
-- from the recovered name to any other space in that same context.
example {G D : World.{u+1}} (q : World.Arr D G)
    (a : Hom G.lock.obj Codes.U.{u}) (b : Hom D.lock.obj DirectedUniverse.Spaces.{u})
    (h : Nonempty ((iNull ((Codes.el a).pull G.unit)).pull q).Value) :
    ∃ c : Hom D.lock.obj DirectedUniverse.Spaces.{u},
      DirectedUniverse.embed.comp c = a.comp (World.freeze q) ∧
      Nonempty (directed.pull (Families.pair c b)).Value := by
  obtain ⟨c, hc, _⟩ := (null_iff_space (G:=G) (D:=D) a q).mp h
  exact ⟨c, hc, directed_at D.lock c b⟩

end Codes

end ModalExamples

namespace DirectedExamples
open RSTT.ModalSTT RSTT.ModalSTT.Directed
variable {th : ModalTheory} {g : Raw} {D : Scope th g}

example (a : Code D) : Line a a := Line.constant a
example (a b : Code D) : Shows (fun _ => False) (.directed a b) := .univalence a b
example (T : Locked D) : Shows (fun p => p = .null T) (.discrete T) :=
  .mp (.recover T) (.hyp rfl)

end DirectedExamples

namespace DirectedExamples
open RSTT.ModalSTT RSTT.ModalSTT.Directed
variable {th : ModalTheory} {g : Raw} {D : Scope th g} {a b : Code D}

example (t u : Operation th) (k : Map a b) (x : Pt a) :
    Proves th g (.path g b.el (u.apply (t.apply (k.app x))).val
      (k.app (u.apply (t.apply x))).val) :=
  .unique (.map u (.map t (.realize k x))) (.realize k _)

example (t : Operation th) (k : Map a b) (x : Pt a) (C : Raw)
    (v : Derives th (.t g C)) :
    Proves th (.ext g C) (.pull (.ext g C) g (.drop g C) (square t k x)) :=
  naturality_after (.ext D.c v) (.drop D.c v) t k x

end DirectedExamples

namespace DirectedExamples
open RSTT.ModalSTT RSTT.ModalSTT.Directed
open RSTT.Simplicial RSTT.Simplicial.Transfer RSTT.Simplicial.Split
open DirectedUniverse.Modal.Resolved World.CodesModel
universe u

example : Proves Inputs .empty conclusion := Directed.equality
example : Derives Inputs (.t .empty conclusion) := Directed.typed
example (f : World.Val poly.{u}) (extra : Nat → World.Value.{u+1}) :
    Internal.inputs f extra 6 = .bad ∧ Internal.inputs f extra 7 = .bad :=
  ⟨rfl,rfl⟩
example (f : World.Val poly.{u}) : Nonempty (TypeOver.identity poly f identityOp).Value :=
  Internal.equality f

example (G : World.{u+1}) (a b : Double.Hom G.obj DirectedUniverse.Spaces.{u})
    (x : World.Val (space G a)) (k : Parameter.Field (space G a) (space G b))
    (f : World.Val poly.{u}) :
    Nonempty (TypeOver.identity (space G b)
      (Internal.actAt G f b (Internal.send G a b k x))
      (Internal.send G a b k (Internal.actAt G f a x))).Value :=
  Internal.square G a b x k f

end DirectedExamples

namespace DirectedExamples
open RSTT.ModalSTT RSTT.ModalSTT.Directed RSTT.Simplicial RSTT.Simplicial.Split
open DirectedUniverse.Modal.Resolved World.CodesModel
universe u

example {th : ModalTheory} {g : Raw} {D : Scope th g} {G : World.{u+1}}
    {ρ : Nat → World.Value.{u+1}} (r : Reading ρ D G) {a b : Code D}
    (k : Directed.Map a b) (v : World.Val (r.decoded a)) :
    Nonempty (TypeOver.identity (r.decoded b)
      (r.carry (.glue k) (.id _) v) ((r.field k).pull (graph v))).Value :=
  r.beta k v

end DirectedExamples

namespace DiagramExamples
open RSTT.Simplicial RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Double
open DirectedUniverse DirectedUniverse.Modal.Resolved World.CodesModel Diagrams
open Transfer.Geometric Transfer.Reedy RSTT.Simplicial.Split
universe u

variable {C W : Double.{u+1}} (F G : Hom C Spaces.{u})

example : Levelwise (components F G) := Diagrams.Internal.transfer (fun x => x) F G

example : Presentation.functorHom F G W ≃ Hom W (arrows F G) :=
  Presentation.endpoints F G W

example (l : Hom (prod W intervalObject) C) (k : Diagrams.Field F G) (x : Fiber F l 0) :
    Nonempty (Pointed.Relative (G.comp (Diagrams.face l 1))
      (Diagrams.apply k (Diagrams.face l 1) (push F l x)).map
      (push G l (Diagrams.apply k (Diagrams.face l 0) x)).map) :=
  Diagrams.naturality l k x

end DiagramExamples

namespace DiagramYonedaExamples
open RSTT.Simplicial RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Double
open DirectedUniverse DirectedUniverse.Modal.Resolved World.CodesModel Diagrams
open LeanFormalizations.CompleteSegalSpaces
universe u

example {C : Double.{u+1}} (F : Hom C Spaces.{u}) (h : IsCompleteSegalSpaceSpec (Reedy.obj C))
    (v : Vertex (Reedy.obj C)) :
    HigherToposTheory.simplicialGeometricWeakEquivalences
      (covariantYonedaEvaluation (Reedy.map (Yoneda.display F)) v) :=
  Yoneda.native F h v

example {C : Double.{u+1}} (F : Hom C Spaces.{u}) (x : Hom Split.terminal.{u+1} C) :
    Split.Levelwise (Yoneda.evaluate x F) := Yoneda.equivalence x F

end DiagramYonedaExamples

namespace CategoryExamples
open HigherToposTheory RSTT.Simplicial.DirectedUniverse.Modal.Resolved World
universe u

noncomputable example : Val Categories.category.{u} ≃ SmallQuasicategory.{u} := Categories.named

example (a b : Val Categories.category.{u}) :
    simplicialGeometricWeakEquivalences (Categories.directed a b) :=
  Categories.directed_weak a b

end CategoryExamples
