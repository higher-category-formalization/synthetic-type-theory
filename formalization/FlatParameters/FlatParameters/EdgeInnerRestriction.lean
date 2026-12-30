import FlatParameters.EdgeInnerSupport

/-! Restricting a section from a larger face to a smaller face under pointwise locality. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition.Inner
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (orth rows slice)
open MarkDistribution (mark)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000


open GluingHorn (total rim predProp pairwiseType chosen recoverType qi)
def faces (k : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  GluingHorn.factors k fun t h r d =>
  k (predProp t h) fun m => k (predProp t r) fun n => k (contained t r h) fun j =>
  k (all t fun i => arr (app h i) (TT.localAt (app r i) (app d i))) (body t h r d m n j)

def forget (t h r d j : Form) := lam (rim t h d) fun v => lam (total t r) fun z =>
  app v (pair (total t h) (fst z) (two j (fst z) (snd z)))
def values (t r v i : Form) := lam (app r i) fun u => app v (pair (total t r) i u)
def evaluateValue (t r d v i : Form) := lam (app r i) fun u =>
  app (lam (app d i) id) (app v (pair (total t r) i u))
def extend (t h r d l : Form) := lam (rim t r d) fun v => lam (total t h) fun z =>
  chosen (two l (fst z) (snd z)) (values t r v (fst z))
def sectionRule := faces all fun t h r d _ _ j _ =>
  isEquiv (rim t h d) (rim t r d) (forget t h r d j)
def sectionBody := lam qi fun inv => lam pairwiseType fun ext => lam recoverType fun use =>
  faces lam fun t h r d m n j l =>
    let a := rim t h d
    let b := rim t r d
    let f := forget t h r d j
    let g := extend t h r d l
    let p := lam a fun v =>
      let k := lam t fun i => lam (app h i) fun u =>
        let path := lam (app r i) fun w => ap (evaluateValue t h d v i) (three m i (two j i w) u)
        six use (app r i) (app d i) (two l i u) (values t r (app f v) i) (app (values t h v i) u) path
      six ext t h (lam (total t h) fun z => app d (fst z)) (app g (app f v)) v k
    let q := lam b fun v =>
      let k := lam t fun i => lam (app r i) fun u =>
        let path := lam (app r i) fun w => ap (evaluateValue t r d v i) (three n i w u)
        six use (app r i) (app d i) (two l i (two j i u)) (values t r v i) (app (values t r v i) u) path
      six ext t r (lam (total t r) fun z => app d (fst z)) (app f (app g v)) v k
    six inv a b f g p q
def sectionArgs := arr qi (arr pairwiseType (arr recoverType sectionRule))

theorem sectionChecked : Every .empty (sectionBody 0) (sectionArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def pairwiseOp := evaluate (GluingHorn.pairwiseTerm 0) extProof.read GluingHorn.pairElim.read
theorem pairwiseReady : Every .empty pairwiseOp (pairwiseType 0) :=
  (GluingHorn.pairwiseChecked.app GluingHorn.feTyped).app GluingHorn.pairChecked
def sectionOp := Expr.two .app (evaluate (sectionBody 0) (qinvRule 0).read pairwiseOp) GluingHorn.recoverOp
theorem sectionTyped (Γ : Env) : Judges Γ sectionOp (sectionRule 0) := by
  have a : Judges Γ (sectionBody 0) (sectionArgs 0) := sectionChecked.closed 0 Γ
  have h := (a.app (qinv Γ 0)).app (pairwiseReady.closed 0 Γ)
  exact h.app (GluingHorn.recoverTyped.closed 0 Γ)

end RSTT.FlatParameters.Derivation.EdgeComposition.Inner
