import FlatParameters.Fiber38Application
import FlatParameters.FamilyNames
import FlatParameters.Directed38Stable

/-! The record map on the chosen action differs by beta
conversion from the readout. The map on the fixed-endpoint hom
type retains both endpoint transports. -/
namespace RSTT.FlatParameters.Derivation.Fiber38
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 36000
set_option maxHeartbeats 6400000
set_option pp.maxSteps 2000

open Apply (acts arrows recordMap records)
open HomEndpoints (separate)

def actionOp := Expr.bind .lam TT.cat.power (Edge38.send (.var 0))
def imageAt (a b : Expr) := Apply.eval TT.cat TT.objects actionOp a b
def fixed (a b : Expr) := separate TT.cat a b
def premise := Detection.embedding TT.cat.power Diagram38.arrowType Edge38.read

theorem actionTyped (Γ : Env) : Judges Γ actionOp (acts TT.cat TT.objects) := by
  have p := Judges.here (Γ:=Γ) (a:=TT.cat.power)
  rw [Expr.closed_wk _ 0 (Edge38.edgesTyped .empty).scope] at p
  rw [acts,Expr.closed_wk _ 0 (Categories.objectsTyped .empty).scope]
  exact .lam (Edge38.edgesTyped Γ) (Edge38.sendTyped p)

theorem actionBeta (f : Expr) : Conv (.two .app actionOp f) (Edge38.send f) := by
  refine .trans .beta ?_
  rw [← sub_replace,Edge38.sub_send]
  exact .refl _

theorem recordBeta : Conv (recordMap TT.cat TT.objects actionOp) Edge38.read := by
  rw [recordMap,Display.eval,Expr.closed_wk _ 0 (Categories.objectsTyped .empty).scope,
    Expr.closed_wk _ 0 (actionTyped .empty).scope]
  exact .bind (.refl _) (.pack (.refl _) (.refl _)
    (.pack (.refl _) (.refl _) (actionBeta _)))

theorem recordTyped (Γ : Env) :
    Judges Γ (recordMap TT.cat TT.objects actionOp) (TT.cat.power.fn Diagram38.arrowType) := by
  let Δ := Γ.bind TT.cat.power
  have p := Judges.here (Γ:=Γ) (a:=TT.cat.power)
  rw [Expr.closed_wk _ 0 (Edge38.edgesTyped .empty).scope] at p
  have t := (actionTyped Δ).app p
  rw [← sub_replace,Apply.sub_arrows,sub_replace,Expr.sub_wk] at t
  rw [recordMap,Display.eval,Expr.closed_wk _ 0 (Categories.objectsTyped .empty).scope,
    Expr.closed_wk _ 0 (actionTyped .empty).scope]
  exact .lam (Edge38.edgesTyped Γ) (Diagram38.recordTyped (Edge38.typeAt p (.basic .lo))
    (Edge38.typeAt p (.basic .hi)) t)

variable {Γ : Env} {a b e : Expr}
theorem recordsTyped (he : Judges Γ e premise) :
    Judges Γ e (records TT.cat TT.objects actionOp) := by
  refine he.conv (Detection.embeddingTyped (Edge38.edgesTyped Γ) (Diagram38.arrowTypeTyped Γ)
    (recordTyped Γ)) ?_
  have k := convFeed (.refl TT.cat.power) recordBeta.symm
    (Detection.embedding (.var 1) Diagram38.arrowType (.var 0))
  simp only [Detection.sub_embedding,sub,feed1,feed0] at k
  exact k

theorem embedding (he : Judges Γ e premise) (ha : Judges Γ a TT.cat) (hb : Judges Γ b TT.cat) :
    ∃ k, Judges Γ k (Detection.embedding (fixed a b) (SingletonMap.functors a b) (imageAt a b)) :=
  Apply.atEnds (Categories.categoryTyped Γ) (Categories.objectsTyped Γ)
    (actionTyped Γ) (FamilyPaths.objectEmbedding Γ) (recordsTyped he) ha hb

def mapSpec (t d a b : Expr) := (separate t a b).fn (arrows d a b)
def mapsFrom (t d a : Expr) := Expr.bind .pi t
  (mapSpec (t.wk 0) (d.wk 0) (a.wk 0) (.var 0))
def onBoth (t d : Expr) := Expr.bind .pi t (mapsFrom (t.wk 0) (d.wk 0) (.var 0))
def withMap (t : Expr) := Expr.bind .pi (t.fn (.univ 0))
  ((acts (t.wk 0) (.var 0)).fn (onBoth (t.wk 0) (.var 0)))

theorem sub_mapSpec (σ : Sub) (t d a b : Expr) :
    sub σ (mapSpec t d a b) = mapSpec (sub σ t) (sub σ d) (sub σ a) (sub σ b) := by
  rw [mapSpec,sub_fn,HomEndpoints.sub_separate,Apply.sub_arrows]; rfl
theorem sub_mapsFrom (σ : Sub) (t d a : Expr) :
    sub σ (mapsFrom t d a) = mapsFrom (sub σ t) (sub σ d) (sub σ a) := by
  simp only [mapsFrom,sub,sub_mapSpec,sub_wk]; rfl
theorem sub_onBoth (σ : Sub) (t d : Expr) :
    sub σ (onBoth t d) = onBoth (sub σ t) (sub σ d) := by
  simp only [onBoth,sub,sub_mapsFrom,sub_wk]; rfl
theorem sub_withMap (σ : Sub) (t : Expr) : sub σ (withMap t) = withMap (sub σ t) := by
  simp only [withMap,sub,sub_fn,Apply.sub_acts,sub_onBoth,sub_wk]; rfl

theorem imageTyped (ha : Judges Γ a TT.cat) (hb : Judges Γ b TT.cat) :
    Judges Γ (imageAt a b) ((fixed a b).fn (SingletonMap.functors a b)) := by
  have k : Judges Γ (rawMap 0) (rawType 0) := mapChecked.closed 0 Γ
  have h : Judges Γ (Apply.interval (rawMap 0)) (.bind .pi (.univ 1) (withMap (.var 0))) :=
    ((k.app (.basic .interval)).app (.basic .lo)).app (.basic .hi)
  have t := h.app (Categories.categoryTyped Γ)
  rw [← sub_replace,sub_withMap] at t
  change Judges _ _ (withMap TT.cat) at t
  have d := t.app (Categories.objectsTyped Γ)
  rw [← sub_replace,sub_fn,Apply.sub_acts,sub_onBoth,sub_replace,Expr.sub_wk] at d
  change Judges _ _ ((acts TT.cat TT.objects).fn (onBoth TT.cat TT.objects)) at d
  have m := (d.applyFn (actionTyped Γ)).app ha
  rw [← sub_replace,sub_mapsFrom] at m
  simp only [sub_replace,Expr.sub_wk] at m
  change Judges _ _ (mapsFrom TT.cat TT.objects a) at m
  have r := m.app hb
  rw [← sub_replace,sub_mapSpec] at r
  simp only [sub_replace,Expr.sub_wk] at r
  exact r

end RSTT.FlatParameters.Derivation.Fiber38
