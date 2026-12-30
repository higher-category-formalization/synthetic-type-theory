import FlatParameters.GluingCutRules

/-! Supply the choice with its two computation laws once for all
small cut problems. -/

namespace RSTT.FlatParameters.Derivation.GluingHorn
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 24000
set_option maxHeartbeats 3800000

def firstLaw := all method fun k => arr (atRight k) (pointRight overlapTerm k)
def firstProof := app viaRight overlapTerm

theorem firstChecked : Every .empty (firstProof 0) (firstLaw 0) := viaRightChecked.app overlapChecked

def collect := lam beforeBeta fun d => lam firstLaw fun b =>
  lam viaConstType fun a => lam method fun k => lam (atRight k) fun r =>
  lam (atConst k) fun l => three d k (two b k r) (two a k l)

def continuation := all method fun k => arr (atRight k) (arr (atConst k) conclusion)
def collectArgs := arr beforeBeta (arr firstLaw (arr viaConstType continuation))

theorem collectChecked : Every .empty (collect 0) (collectArgs 0) :=
  validate (by unfold accepts; decide +kernel)

def collected := three collect prepared firstProof viaConst
theorem collectedChecked : Every .empty (collected 0) (continuation 0) :=
  ((collectChecked.app ready).app firstChecked).app viaConstChecked

def execute := lam continuation fun r => lam eliminateType fun d =>
  lam (U 1) fun x => lam (all extended fun u => arr (atBoundary u) (arr (atSection u) x)) fun k =>
    let s := lam method fun m => lam (atRight m) fun b => lam (atConst m) fun e =>
      five r m b e x k
    two d x s

def executeArgs := arr continuation (arr eliminateType conclusion)

theorem executeChecked : Every .empty (execute 0) (executeArgs 0) :=
  validate (by unfold accepts; decide +kernel)

def withLaws := app execute collected
def cutChoice := Expr.two .app (withLaws 0) complete

theorem cutChoiceTyped (Γ : Env) : Judges Γ cutChoice (conclusion 0) := by
  have a : Judges Γ (withLaws 0) (arr eliminateType conclusion 0) :=
    (executeChecked.app collectedChecked).closed 0 Γ
  exact a.app (completeTyped Γ)

end RSTT.FlatParameters.Derivation.GluingHorn
