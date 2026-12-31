import FlatParameters.Preserved38
import FlatParameters.Edge38Forward
import FlatParameters.IteratedGluePull

/-! Obtain preservation over the universal parameter space of edges.
The cylinder over its identity function classifies a record. Move
both names and the preservation witness along the pointwise readout
comparison, then reindex to a small line. -/
namespace RSTT.FlatParameters.Derivation.Preserved38
open TT
set_option maxRecDepth 36000
set_option maxHeartbeats 6400000
set_option pp.maxSteps 3000
namespace Universal
open Diagram38 (data dataOf dataAt dataTyped arrowType arrowTypeTyped)
open Edge38 (readTyped edgesTyped)
open GlueLift (Preserves)
variable {Γ : Env} {x u v w p z : Expr}

theorem move (hx : Judges Γ x (.univ 1)) (hu : Judges Γ u (x.fn arrowType))
    (hv : Judges Γ v (x.fn arrowType)) (hw : Judges Γ w (data x u))
    (hp : Judges Γ p (.two .ident u v)) : ∃ k, Judges Γ k (data x v) := by
  let a := x.fn arrowType
  have t := Judges.here (Γ:=Γ) (a:=x.fn arrowType)
  rw [wk_fn,Edge38.wk_arrow] at t
  have d := dataTyped (hx.wk a) t
  have q := (hx.fn (arrowTypeTyped Γ)).transport hu d (d:=w) (by rw [dataAt]; exact hw) hv hp
  rw [dataAt] at q
  exact ⟨_,q⟩

theorem readData (Γ : Env) : ∃ k, Judges Γ k (data TT.cat.power Edge38.read) := by
  have x := edgesTyped Γ
  have id := Canonical.idTyped x
  have h := readTyped Γ
  have u := x.after h id
  have t := x.fn (arrowTypeTyped Γ)
  obtain ⟨_,a⟩ := Edge38.pointwise x id
  have b := (Judges.piEta h).conv (.ident t u h)
    (.two (.bind (.refl _) (.two (.refl _) (.symm .beta))) (.refl _))
  have r := Edge38.imageTyped x id
  have k := dataOf ((Diagram38.mapTyped x).applyFn ((Edge38.uncurryTyped x).applyFn id))
  exact move x r h k (t.concat r u h a b)

def start := Diagram38.source TT.cat.power Edge38.read
def finish := Diagram38.dest TT.cat.power Edge38.read
def send := Diagram38.arrow TT.cat.power Edge38.read

theorem reindex (hz : Judges Γ z TT.cat.power.power) :
    ∃ k, Judges Γ k (Preserves I (after I start z) (after I finish z) (after I send z)) := by
  obtain ⟨u,hu⟩ := readData Γ
  have x := edgesTyped Γ
  have h := readTyped Γ
  have k := Categories.tailTyped (Categories.tailTyped hu)
  exact ⟨_,IteratedGlue.reindex (.basic .interval) (Diagram38.sourceTyped x h)
    (Diagram38.destTyped x h) (Diagram38.arrowTyped x h) hz k⟩

end Universal
end RSTT.FlatParameters.Derivation.Preserved38
