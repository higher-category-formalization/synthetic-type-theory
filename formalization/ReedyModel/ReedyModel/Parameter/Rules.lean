import ReedyModel.Parameter.Squares

/-! Applying each interpretation to the newest variable and reindexing it. -/
namespace RSTT.Simplicial.Split.Parameter.Passage
open Transfer Double Families Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
open Pasting
noncomputable section
universe u
variable {W V E : Double.{u}} (h : IsReedyFibrant (obj E))
set_option maxHeartbeats 90000
set_option maxRecDepth 400

structure Interpretation where
  obj : Test → TypeOver terminal.{u}
  side : Field (obj .segal) (obj .fillers)
  make : Field (obj .fillers) (obj .segal)
  project : Field (obj .fillers) (obj .restriction)
  fiber : Field (obj .restriction) (obj .fillers)

namespace Interpretation
variable (M : Interpretation.{u}) {i j : Test}

def run {i j} : Passage i j → Field (M.obj i) (M.obj j)
  | .id i => fresh (M.obj i)
  | .spine => M.side
  | .compose => M.make
  | .projection => M.project
  | .strict => M.fiber
  | .seq (i := a) (j := b) f g =>
    (run g).pull (Sec.extend (p := (M.obj b).d.p) (a := (M.obj b).name)
      (M.obj a).projection (run f))

def evaluate (p : Passage i j) (g : Hom W terminal.{u}) (s : ((M.obj i).pull g).Value) :
    ((M.obj j).pull g).Value :=
  (M.run p).pull (Sec.extend (p := (M.obj i).d.p) (a := (M.obj i).name) g s)

theorem natural (p : Passage i j) (g : Hom W terminal.{u}) (s : ((M.obj i).pull g).Value)
    (k : Hom V W) : (M.evaluate p g s).pull k = M.evaluate p (g.comp k) (s.pull k) := rfl

theorem seq_eval {k} (p : Passage i j) (q : Passage j k) (g : Hom W terminal.{u})
    (s : ((M.obj i).pull g).Value) :
    M.evaluate (p.seq q) g s = M.evaluate q g (M.evaluate p g s) := rfl

def denote (p : Passage i j) : (arrow (M.obj i) (M.obj j)).Value :=
  lam (M.run p)

theorem beta (p : Passage i j) (x : (M.obj i).Value) :
    Geometry.useArrow (x := M.obj i) (y := M.obj j) (M.denote p) x =
      M.evaluate p (.id _) x :=
  congrArg (fun t => Sec.pull t (graph x)) (piBeta (M.run p))

theorem compare (p : Passage i j) (q : Passage j i) :
    Nonempty (M.obj i).Value ↔ Nonempty (M.obj j).Value :=
  ⟨Nonempty.map (Geometry.useArrow (x := M.obj i) (y := M.obj j) (M.denote p)),
    Nonempty.map (Geometry.useArrow (x := M.obj j) (y := M.obj i) (M.denote q))⟩

end Interpretation

def model : Interpretation.{u} where
  obj := family h
  side := ((alongSpine h (isSegal h).projection).mp ⟨fresh (isSegal h)⟩).some
  make := ((alongSpine h (middle h).projection).mpr ⟨fresh (middle h)⟩).some
  project := ((alongProjection h (middle h).projection).mp ⟨fresh (middle h)⟩).some
  fiber := ((alongProjection h (restrictionTest h).projection).mpr ⟨fresh (restrictionTest h)⟩).some

theorem coherent {i j} (p q : Passage i j) :
    Nonempty (TypeOver.identity (arrow (family h i) (family h j))
      ((model h).denote p) ((model h).denote q)).Value :=
  LocalProp.path (LocalProp.implies (family h i) (family h j) (prop h j)) _ _

/-- Both input arrows are used. The HCFP comparison enters only for
the restriction predicate. -/
theorem transfer (p : Passage .segal .restriction) (q : Passage .restriction .segal) :
    Nonempty (isSegal h).Value ↔ IsSegalSpace (obj E) :=
  ((model h).compare p q).trans (tested h)

end
end RSTT.Simplicial.Split.Parameter.Passage
