import FlatParameters.Diagram38Forward
import FlatParameters.SquareTransportValue

/-! Pointwise transport in the classified family. -/
namespace RSTT.FlatParameters.Derivation.Edge38
open TT Diagram38
set_option maxRecDepth 33000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 1300

def obj (x : Expr) := Expr.two .app TT.objects x
def atEnd (f t : Expr) := obj (.two .app f t)
def lift := Glue36.Applied.choices Categories.decodeConditions
def send (f : Expr) := Expr.bind .lam (atEnd f (.basic .lo))
  (.two .app (.one .fst (evaluate lift (f.wk 0) (.var 0))) (.basic .hi))
def view (f : Expr) := record (atEnd f (.basic .lo)) (atEnd f (.basic .hi)) (send f)
def read := Expr.bind .lam TT.cat.power (view (.var 0))
variable {Γ : Env} {f : Expr}
theorem edgesTyped (Γ : Env) : Judges Γ TT.cat.power (.univ 1) :=
  (Judges.basic .interval).fn (Categories.categoryTyped Γ)
theorem typeAt (hf : Judges Γ f TT.cat.power) {t : Expr} (ht : Judges Γ t (.basic .interval)) :
    Judges Γ (atEnd f t) (.univ 0) :=
  (Categories.objectsTyped Γ).applyFn (hf.applyFn ht)

theorem liftTyped (Γ : Env) : Judges Γ lift (Display.sections TT.cat.power Categories.lifts
    (powMap TT.cat TT.objects)) := Categories.decoderCoherent Γ

theorem sub_end (s : Sub) (f t : Expr) : sub s (atEnd f t) = atEnd (sub s f) (sub s t) := by
  rw [atEnd,obj,sub,constSub _ (Categories.objectsTyped .empty),sub]; rfl

theorem sub_send (s : Sub) (f : Expr) : sub s (send f) = send (sub s f) := by
  simp only [send,sub,sub_end,evaluate,constSub _ (liftTyped .empty),sub_wk]
  rfl

theorem sub_view (s : Sub) (f : Expr) : sub s (view f) = view (sub s f) := by
  simp only [view,sub_record,sub_send,sub_end,sub]

theorem beta (f : Expr) : Conv (.two .app read f) (view f) := by
  refine .trans .beta ?_
  rw [← sub_replace,sub_view]
  exact .refl _

theorem endpoint {z : Expr} (hf : Judges Γ f TT.cat.power) (hz : Judges Γ z (atEnd f (.basic .lo))) :
    Judges Γ (SquareTransport.endpoint lift f z) (atEnd f (.basic .hi)) := by
  have v := Display.sectionAt (liftTyped _) hf
  have y := (Judges.basic .interval).after (Categories.objectsTyped Γ) hf
  have q := v.conv (SquareTransport.localTyped y) (.trans (.two (.refl _) (powBeta _ _ _)) .beta)
  have h := hz.conv (y.applyFn (.basic .lo)) (afterBeta _ _ _ _).symm
  exact (SquareTransport.chosenTyped y q h).conv (typeAt hf (.basic .hi)) (afterBeta _ _ _ _)

theorem sendTyped (hf : Judges Γ f TT.cat.power) :
    Judges Γ (send f) ((atEnd f (.basic .lo)).fn (atEnd f (.basic .hi))) := by
  let a := atEnd f (.basic .lo)
  have h := hf.wk a
  rw [Expr.closed_wk _ 0 (edgesTyped .empty).scope] at h
  have z : Judges (Γ.bind a) (.var 0) (atEnd (f.wk 0) (.basic .lo)) := by
    have e := Judges.here (Γ:=Γ) (a:=a)
    rw [show a.wk 0 = atEnd (f.wk 0) (.basic .lo) by unfold a; rw [wk_subst,sub_end,← wk_subst]; rfl] at e
    exact e
  rw [Expr.fn,show (atEnd f (.basic .hi)).wk 0 = atEnd (f.wk 0) (.basic .hi) by
    rw [wk_subst,sub_end,← wk_subst]; rfl]
  exact .lam (typeAt hf (.basic .lo)) (endpoint h z)

theorem viewTyped (hf : Judges Γ f TT.cat.power) : Judges Γ (view f) arrowType :=
  recordTyped (typeAt hf (.basic .lo)) (typeAt hf (.basic .hi)) (sendTyped hf)

theorem readTyped (Γ : Env) : Judges Γ read (TT.cat.power.fn arrowType) := by
  have p := Judges.here (Γ:=Γ) (a:=TT.cat.power)
  rw [Expr.closed_wk _ 0 (edgesTyped .empty).scope] at p
  exact .lam (edgesTyped Γ) (viewTyped p)

end RSTT.FlatParameters.Derivation.Edge38
