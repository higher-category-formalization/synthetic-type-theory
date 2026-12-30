import FlatParameters.ReturnCriterion
import FlatParameters.CoherentCriterion

/-! The residual geometric input may use the pointwise Segal condition.
The application to the Rezk test weakens under that binder. -/
namespace RSTT.FlatParameters.Realization
open TT Derivation LocalSelection Form
set_option maxRecDepth 32000
set_option maxHeartbeats 6400000
variable {Γ : Env} {u : Expr}

def line (Γ : Env) := (Γ.bind edge).bind Pointed.evidence
def segal (a : Form) := all I fun i => TT.segal (app a i)
def pointwise := segal (free 0) 2
def withSegal (Γ : Env) := (line Γ).bind pointwise
def context (Γ : Env) := (withSegal Γ).bind (Pointed.index.wk 0)

def needed := rename (up Nat.succ) fields
def checkAt (u : Expr) := Expr.two .app (rename (up Nat.succ) useTest) u
def compare (u : Expr) := Expr.bind .lam (Pointed.index.wk 0) (checkAt u)

theorem pointwiseTyped (Γ : Env) : Judges (line Γ) pointwise (.univ 0) :=
  ofOld (g:=[Pointed.evidence,edge]) (TT.checked 120 rfl)
    (Extends.bind (Extends.bind Extends.empty _) _)

theorem extend (Γ : Env) : RenOK (Pointed.context Γ) (context Γ) (up Nat.succ) :=
  RenOK.under (RenOK.weak (Γ:=line Γ) (μ:=.plain) (b:=pointwise))

theorem overPoint (hu : Judges (context Γ) u needed) :
    Judges (context Γ) (checkAt u) (rename (up Nat.succ) goal) := by
  have k := (reduceAt Γ).ren (extend Γ)
  rw [ren_fn] at k
  exact k.applyFn hu

theorem compareSegal (hu : Judges (context Γ) u needed) :
    Judges (withSegal Γ) (compare u) (compared (free 0) 3) := by
  have k := Judges.lam ((Pointed.indexTyped Γ).wk pointwise) (overPoint hu)
  have g : Judges (Γ.bind edge) (compared (free 0) 1) (.univ 0) :=
    ofOld (g:=[edge]) (TT.checked 110 rfl) (Extends.empty.bind _)
  exact k.conv ((g.wk Pointed.evidence).wk pointwise) (convWk (convWk pathsBeta))

def lambda (v : Expr) :=
  Expr.bind .lam edge (.bind .lam Pointed.evidence (.bind .lam pointwise v))
def conditional (b : Form → Form) := statement fun a => arr (Pointed.given a) (arr (segal a) (b a))
theorem obligation (hu : Judges (context Γ) u needed) :
    Judges Γ (lambda (compare u)) (conditional compared) :=
  .lam (edgeTyped Γ) (.lam (Pointed.evidenceTyped Γ) (.lam (pointwiseTyped Γ) (compareSegal hu)))

def choicesProp (u : Expr) :=
  lambda (.two .app (((Expr.two .app ((raw Selection.liftProof).wk 0)
    (.var 0)).wk 0).wk 0) (compare u))

theorem unique (hu : Judges (context Γ) u needed) :
    Judges Γ (choicesProp u) (conditional fun a => LocalSelection.prop (TT.hasLocal a)) := by
  have f := ((uniqueLifts Γ).wk edge).app (Judges.here (Γ:=Γ) (a:=edge))
  have k : Judges (withSegal Γ) _ ((compared (free 0) 3).fn (LocalSelection.prop (TT.hasLocal (free 0)) 3)) :=
    (f.wk Pointed.evidence).wk pointwise
  exact .lam (edgeTyped Γ) (.lam (Pointed.evidenceTyped Γ) (.lam (pointwiseTyped Γ)
    (k.applyFn (compareSegal hu))))

end RSTT.FlatParameters.Realization
