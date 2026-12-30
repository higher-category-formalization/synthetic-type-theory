import ModalUniverses.DiagramHom
import ModalSpaces.Syntax

/-! Identify the source with actual endpoint-preserving lines in S^C.
We also give the proof transfer for the two diagram terms of directed
univalence, with abstraction over C in both path constructors. -/
open CategoryTheory Limits HomotopicalAlgebra MorphismProperty
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.CodesModel
open RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Double
open RSTT.Simplicial.Transfer.Reedy RSTT.Simplicial.Families RSTT.Simplicial.Split
open RSTT.Simplicial.Transfer.Geometric RSTT.Simplicial.Families.Covariant
open RSTT.Simplicial.UniverseExtension Inverse
open RSTT.ModalSTT RSTT.ModalSTT.Directed
open Lock Rules OpenCodes.Geometry
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
namespace Diagrams
namespace Presentation

variable {C W Z : Double.{u+1}} (a b : Hom C Spaces.{u})

abbrev diagram (C : Double.{u+1}) := Double.power C Spaces.{u}
abbrev lines (C : Double.{u+1}) := Double.power intervalObject (diagram C)
def ends (C : Double.{u+1}) : Hom (lines C) (prod (diagram C) (diagram C)) :=
  pair (atEnd _ 0) (atEnd _ 1)

abbrev functorHom (W : Double.{u+1}) :=
  Sec (ends C) (pair (curry (a.comp (snd W C))) (curry (b.comp (snd W C))))

def exchange {X : Double.{u+1}} {A : Double.{0}} :
    Hom (prod (prod W X) A) (prod (prod W A) X) :=
  ⟨fun z => ((z.1.1,z.2),z.1.2),fun _ _ _ => rfl⟩

def transpose (h : Hom W (lines C)) : Hom (prod W C) Action.arrows :=
  curry ((uncurry (uncurry h)).comp exchange)

def untranspose (k : Hom (prod W C) Action.arrows) : Hom W (lines C) :=
  curry (curry ((uncurry k).comp
    (show Hom (prod (prod W intervalObject) C) (prod (prod W C) intervalObject) from
      ⟨fun z => ((z.1.1,z.2),z.1.2),fun _ _ _ => rfl⟩)))

theorem cancel (k : Hom (prod W C) Action.arrows.{u}) : transpose (untranspose k) = k := by
  unfold transpose untranspose
  rw [uncurry_curry,uncurry_curry]
  exact curry_uncurry k

theorem recover (h : Hom W (lines C)) : untranspose (transpose h) = h := by
  unfold untranspose transpose
  rw [uncurry_curry]
  exact (congrArg curry (curry_uncurry (uncurry h))).trans (curry_uncurry h)

theorem at_face (h : Hom W (lines C)) (i : Fin 2) :
    (atEnd _ i).comp (transpose h) = uncurry ((atEnd _ i).comp h) :=
  at_curry _ _

theorem boundary (h : Hom W (lines C)) :
    Action.endpoints.comp (transpose h) = (pair a b).comp (snd W C) ↔
    (ends C).comp h = pair (curry (a.comp (snd W C))) (curry (b.comp (snd W C))) := by
  have e (f : Hom W (diagram C)) (g : Hom (prod W C) Spaces.{u}) :
      uncurry f = g ↔ f = curry g := by
    constructor
    · intro h
      exact (curry_uncurry f).symm.trans (congrArg curry h)
    · rintro rfl
      exact uncurry_curry _
  constructor
  · intro p
    have l := (e _ _).mp ((at_face h 0).symm.trans (congrArg (fst _ _).comp p))
    have r := (e _ _).mp ((at_face h 1).symm.trans (congrArg (snd _ _).comp p))
    exact Hom.ext fun z => Prod.ext (Hom.at l z) (Hom.at r z)
  · intro p
    have l := (at_face h 0).trans ((e _ (a.comp (snd W C))).mpr (congrArg (fst _ _).comp p))
    have r := (at_face h 1).trans ((e _ (b.comp (snd W C))).mpr (congrArg (snd _ _).comp p))
    exact Hom.ext fun z => Prod.ext (Hom.at l z) (Hom.at r z)

def present (h : functorHom a b W) : Hom W (arrows a b) :=
  Sections.bind ⟨transpose h.map,(boundary _ _ _).mpr h.lies⟩

theorem present_eq (h : functorHom a b W) :
    (Sections.body (present a b h)).map = transpose h.map :=
  congrArg Sec.map (Sections.beta (a:=pair a b)
    ⟨transpose h.map,(boundary _ _ _).mpr h.lies⟩)

def endpoints (W : Double.{u+1}) : functorHom a b W ≃ Hom W (arrows a b) where
  toFun := present a b
  invFun s := ⟨untranspose (Sections.body s).map,(boundary a b _).mp (by
    rw [cancel]; exact (Sections.body s).lies)⟩
  left_inv h := Sec.ext ((congrArg untranspose (present_eq a b h)).trans (recover _))
  right_inv s := Sections.ext ((present_eq a b _).trans (cancel _))

theorem present_pull (h : functorHom a b W) (p : Hom Z W) :
    present a b ⟨h.map.comp p,by
      have e := congrArg (fun f => Hom.comp f p) h.lies
      exact e.trans (Hom.ext fun z => Prod.ext
        (Hom.at (curry_pre p (a.comp (snd W C))).symm z)
        (Hom.at (curry_pre p (b.comp (snd W C))).symm z))⟩ =
    (present a b h).comp p := by
  apply Sections.ext
  refine (present_eq _ _ _).trans ?_
  exact (curry_pre (over p C) ((uncurry (uncurry h.map)).comp exchange)).trans
    (congrArg (fun f => Hom.comp f (over p C)) (present_eq a b h).symm)

end Presentation
end Diagrams
end
end RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.CodesModel
