import FlatParameters.ShortEdgesCompare
import FlatParameters.ShortEdgesRight

/-! Compare a specified filler with the triangle it restricts.
Keep the three boundary components abstract until the last step. -/

namespace RSTT.FlatParameters.Derivation.ShortEdges
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

def Frame.predicate (d : Frame) (a : Form) :=
  lam (d.sectionOf a) fun f => lam (d.outgoing a) fun g =>
    lam (eq (app f d.e) (app g d.b)) (d.lifted a f g)
def Frame.exactData (d : Frame) (a t : Form) :=
  three (d.predicate a) (d.first t) (d.last t) (d.corner t)
def Frame.mappedData (d : Frame) (a t : Form) :=
  let z := app (d.project a) t
  three (d.predicate a) (fst z) (fst (snd z)) (snd (snd z))
def uniqueness (f : Frame → Form → Form → Form) := setup all fun d =>
  all (arr d.i (U 0)) fun a => arr (d.inner a)
    (all (d.triangles a) fun t => all (f d a t) fun z => eq (fst z) t)

def compareData := lam recoverType fun c =>
  setup lam fun d => lam (arr d.i (U 0)) fun a => lam (d.inner a) fun e =>
    lam (d.triangles a) fun t => lam (d.lifted a (d.first t) (d.last t) (d.corner t)) fun z =>
      five (applyFrame c d) a (fst z) t e (snd z)
def Frame.plainData (d : Frame) (a t : Form) := d.lifted a (d.first t) (d.last t) (d.corner t)
def compareDataType := arr recoverType (uniqueness Frame.plainData)
theorem compareDataChecked : Every .empty (compareData 0) (compareDataType 0) :=
  validate (by unfold accepts; decide +kernel)

def Frame.readData (d : Frame) (a t : Form) := d.preimage a (app (d.project a) t)
def onRead := uniqueness Frame.readData
theorem readSorted : Every .empty (onRead 0) (.univ 1) :=
  validate (by unfold accepts; decide +kernel)

theorem beta : Conv (uniqueness Frame.plainData 0) (onRead 0) := by
  refine Conv.trans (y := uniqueness Frame.exactData 0) ?_ ?_
  · iterate 11 apply Conv.bind (.refl _)
    apply Conv.bind _ (.refl _)
    exact .symm (.trans (.two (.two .beta (.refl _)) (.refl _)) (.trans (.two .beta (.refl _)) .beta))
  refine Conv.trans (y := uniqueness Frame.mappedData 0) ?_ ?_
  · iterate 11 apply Conv.bind (.refl _)
    apply Conv.bind _ (.refl _)
    apply Conv.two
    · apply Conv.two
      · apply Conv.two (.refl _)
        exact .symm (.trans (.one .beta) .fst)
      exact .symm (.trans (.one (.trans (.one .beta) .snd)) .fst)
    exact .symm (.trans (.one (.trans (.one .beta) .snd)) .snd)
  · iterate 11 apply Conv.bind (.refl _)
    apply Conv.bind _ (.refl _)
    exact .trans (.two (.two .beta (.refl _)) (.refl _)) (.trans (.two .beta (.refl _)) .beta)

def readOp := Expr.two .app (compareData 0) recoverOp
theorem readTyped (Γ : Env) : Judges Γ readOp (onRead 0) := by
  have k : Judges Γ (compareData 0) (compareDataType 0) := compareDataChecked.closed 0 Γ
  exact (k.app (recoverTyped Γ)).conv (readSorted.closed 0 Γ) beta

end RSTT.FlatParameters.Derivation.ShortEdges
