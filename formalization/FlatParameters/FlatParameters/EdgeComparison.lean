import FlatParameters.EdgeSection

/-! Apply the result to any two sections of a map to the actual interval. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition
open TT TT.Form TT.Induction Disjunction
open MarkDistribution (mark)
open RelativeGluing (arrow rows slice orth atMaps ortho)
set_option maxRecDepth 28000
set_option maxHeartbeats 7600000

open Matching (model iffT)
open MarkedRows (obtainAt validAt)
open Promotion.DiagramTest (P pTyped)
def orthType (i : Form) := all (U 0) fun b => arr (arr i b) (arrow (arrow b))
def orthTerm (i : Form) := lam (U 0) fun b => lam (arr i b) (ortho i b)
def markInput (i o s : Form) := lam (U 0) fun b => lam (arr i b) fun j => lam (arr b i) fun v =>
  lam (arrow b) fun d => lam (rows b d) fun t => three s b j (markedHeight b o v d t)
def uses := markInput I lo (orthTerm I)
theorem orthoTyped (Γ : Env) : Judges Γ (orthTerm I 0) (orthType I 0) :=
  obtainAt (x:=orthTerm model.i 6) (t:=orthType model.i 6) Γ (by unfold validAt; decide +kernel)
def markScope := ((Scope.empty.bind (.univ 0)).bind (free 0 1)).bind (orthType (free 0) 2)
theorem markInputReady : Every markScope.env (markInput (free 0) (free 1) (free 2) 3) (testFamily (free 0) 3) :=
  MarkedRows.checkedOpen (σ:=markScope) (by unfold MarkedRows.validOpen; decide +kernel)
open Transpose (add extend)
theorem usesTyped (Γ : Env) : Judges Γ (uses 0) (testFamily I 0) := by
  have e : Rises 0 markScope.env markScope.env := by
    intro j l a h
    rw [RelativeGluing.unshift]
    exact h
  have u := markInputReady e
  rw [RelativeGluing.unshift,RelativeGluing.unshift] at u
  have h : SubOK markScope.env Γ
      (add (add (add (fun _ => .univ 0) (I 0)) (lo 0)) (orthTerm I 0)) := by
    unfold markScope
    refine @extend _ _ _ _ .plain _ ?_ (orthoTyped Γ)
    refine @extend _ _ _ _ .plain _ ?_ (by exact (.basic .lo))
    refine @extend _ _ _ _ .plain _ ?_ (by exact (.basic .interval))
    intro k t ρ z
    cases z.1
  exact u.replace h
def nSpec := all (U 0) fun b => all (arr I b) fun j =>
  all (arrow b) fun d => all (rows b d) fun t => all (arr b I) fun v =>
  arr (app (ortho I b j) (markedHeight b lo v d t)) (result I b j d t v Q)
theorem useBeta : Conv (nSpec 0) (along I uses Q 0) := by
  iterate 5 apply Conv.bind (.refl _)
  refine .bind ?_ (.refl _)
  exact ((conversion _ _ 38).get (by decide +kernel)).down
def baseScope := Scope.empty.bind (.univ 0)
def useScope := (baseScope.bind (testFamily (free 0) 1)).bind (question (free 0) 2)
theorem alongReady : Every useScope.env (along (free 0) (free 1) (free 2) 3) (.univ 1) :=
  MarkedRows.checkedOpen (σ:=useScope) (by unfold MarkedRows.validOpen; decide +kernel)
theorem alongSort (Γ : Env) : Judges Γ (along I uses Q 0) (.univ 1) := by
  have e : Rises 0 useScope.env useScope.env := by
    intro j l a h
    rw [RelativeGluing.unshift]
    exact h
  have u := alongReady e
  rw [RelativeGluing.unshift,RelativeGluing.unshift] at u
  have h : SubOK useScope.env Γ
        (add (add (add (fun _ => .univ 0) (I 0)) (uses 0)) (Q 0)) := by
      unfold useScope baseScope
      refine @extend _ _ _ _ .plain _ ?_ (qTyped Γ)
      refine @extend _ _ _ _ .plain _ ?_ (usesTyped Γ)
      refine @extend _ _ _ _ .plain _ ?_ (by exact (.basic .interval))
      intro k t ρ z
      cases z.1
  exact u.replace h
theorem alongTyped (Γ : Env) :
    Judges Γ (.two .app tapeOp (I 0)) (along I uses Q 0) := by
  have h := alongSort Γ
  have k : Judges Γ (.two .app tapeOp (I 0)) (nSpec 0) := (normalTyped Γ).app (.basic .interval)
  exact k.conv h useBeta
def actual (x : Expr) := evaluate (evaluate x (I 0) (uses 0)) (P 0) (Q 0)
def sectionsOp := Expr.two .app (actual compareEnd)
  (evaluate (actual compareStart) recognizeOp (.two .app tapeOp (I 0)))
def intermediate := compareSection I uses P Q 0
def pairwise := compareSections I uses P 0
def halves := evaluate (actual compareStart) recognizeOp (.two .app tapeOp (I 0))
theorem startTyped (Γ : Env) : Judges Γ (actual compareStart)
    ((trivial I P Q 0).fn ((along I uses Q 0).fn intermediate)) := by
  have h : Judges Γ compareStart (compareArgs 0) := compareReady.closed 0 Γ
  exact (((h.app (.basic .interval)).app (usesTyped Γ)).app (pTyped Γ)).app (qTyped Γ)
theorem endTyped (Γ : Env) : Judges Γ (actual compareEnd) (intermediate.fn pairwise) := by
  have k : Judges Γ compareEnd (compareTwoArgs 0) := compareEndReady.closed 0 Γ
  exact (((k.app (.basic .interval)).app (usesTyped Γ)).app (pTyped Γ)).app (qTyped Γ)
theorem halvesTyped (Γ : Env) : Judges Γ halves intermediate :=
  ((startTyped Γ).applyFn (trivialTyped Γ)).applyFn (alongTyped Γ)
theorem comparisonTyped (Γ : Env) : Judges Γ sectionsOp (compareSections I uses P 0) :=
  (endTyped Γ).applyFn (halvesTyped Γ)

end RSTT.FlatParameters.Derivation.EdgeComposition
