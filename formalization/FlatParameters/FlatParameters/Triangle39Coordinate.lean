import FlatParameters.IntervalSorting
import FlatParameters.MarkedReindex

/-! Join the first coordinate with the second and leave the latter fixed. The proof of the retraction compares the order witnesses after transport. -/
namespace RSTT.FlatParameters.Derivation.Triangle39
open TT
open RelativeGluing (Product sub_Product productTyped)
open Triangle (I shape first second shapeTyped)
set_option maxRecDepth 32000
set_option maxHeartbeats 3400000
set_option pp.maxSteps 1500
namespace Core
open Script Sorting
def assumptions (k : Script → (Script → Script) → Script)
    (body : Script → Script → Script → Script → Script → Script → Script → Script → Script) :=
  k (U 0) fun a => k (op a) fun m => k (op a) fun j =>
  k (unique a m) fun u => k (comm a m) fun d => k (comm a j) fun c =>
  k (absorb a m j) fun b => k (absorb a j m) (body a m j u d c b)

def leJoin (a m j c b x y : Script) :=
  joinPath 0 a (bin m y (bin j x y)) (bin m y (bin j y x)) y
    (ap (app m y) (bin c x y)) (bin b y x)
def project (a m j c b : Script) := lam a fun x => lam a fun y =>
  mk a m (bin j x y) y (leJoin a m j c b x y)
def projection := assumptions lam fun a m j _ _ c b _ => project a m j c b
def signature := assumptions piT fun a m _ _ _ _ _ _ => arr a (arr a (triangle a m))
def pathResult := assumptions piT fun a m j _ _ c b _ =>
  Sorting.retract a m (project a m j c b)
def pathProof := lam (pathType 0) fun comparePath =>
  assumptions lam fun a m j u d c b l =>
  let f := project a m j c b
  let mot := lam (triangle a m) fun t => path t (bin f (fst t) (fst (snd t)))
  lam (triangle a m) fun t => split t mot (lam a fun x => lam (Sorting.fiber a m x) fun v =>
    split v (lam (Sorting.fiber a m x) fun w => path (pair (triangle a m) x w) (bin f x (fst w)))
      (lam a fun y => lam (rel m x y) fun p =>
        let h := joinPath 0 a (bin m x y) (bin m y x) y (bin d x y) p
        let e := joinPath 0 a x (bin j x (bin m x y)) (bin j x y)
          (reversePath 0 a (bin j x (bin m x y)) x (bin l x y))
          (ap (app j x) (asT h (path (bin m x y) y)))
        let k := app (bin comparePath a m) u
        let r := app (bin k x y) p
        app (bin (bin r (bin j x y) e) y (refl y)) (leJoin a m j c b x y)))
def proof := app pathProof (coordinatePath 0)
theorem projectionReady : Every .empty projection.read signature.read :=
  verified (t:=projection) (a:=signature) 90 (by unfold derivable; decide +kernel)
theorem pathReady : Every .empty pathProof.read (arr (pathType 0) pathResult).read :=
  verified (t:=pathProof) (a:=arr (pathType 0) pathResult) 90 (by unfold derivable; decide +kernel)
theorem proofReady : Every .empty proof.read pathResult.read :=
  pathReady.app coordinatePathTyped
end Core

def specialize (f : Expr) :=
  let p := evaluate (.two .app f I) (.basic .meet) (.basic .join)
  Expr.two .app (evaluate (evaluate p (.basic .orderUnique) (.basic .meetComm))
    (.basic .joinComm) (.basic .meetAbsorb)) (.basic .joinAbsorb)
def joinPair := specialize (shift 0 Core.projection.read)
def projectPath := specialize (shift 0 Core.proof.read)
def coordinates (i j : Expr) := evaluate joinPair i j
def project (t : Expr) := coordinates (first t) (second t)
theorem joinPairTyped (Γ : Env) : Judges Γ joinPair (I.fn (I.fn shape)) := by
  have v := (Core.projectionReady.closed 0 Γ).app (.basic .interval)
  have a := (v.app (.basic .meet)).app (.basic .join)
  have b := (a.app (.basic .orderUnique)).app (.basic .meetComm)
  exact ((b.app (.basic .joinComm)).app (.basic .meetAbsorb)).app (.basic .joinAbsorb)
theorem joinPairBeta : Conv joinPair (Core.project (Triangle.symbol .interval)
    (Triangle.symbol .meet) (Triangle.symbol .join) (Triangle.symbol .joinComm)
    (Triangle.symbol .meetAbsorb)).read :=
  ((conversion _ _ 40).get (by decide +kernel)).down

variable {Γ : Env} {t i j : Expr}
theorem coordinatesTyped (hi : Judges Γ i I) (hj : Judges Γ j I) :
    Judges Γ (coordinates i j) shape :=
  ((joinPairTyped Γ).applyFn hi).applyFn hj
theorem projectTyped (ht : Judges Γ t shape) : Judges Γ (project t) shape :=
  coordinatesTyped ht.fst ht.snd.fst
theorem projectPathTyped (Γ : Env) :
    Judges Γ projectPath (.bind .pi shape (.two .ident (.var 0) (project (.var 0)))) := by
  have v := (Core.proofReady.closed 0 Γ).app (.basic .interval)
  have a := (v.app (.basic .meet)).app (.basic .join)
  have b := (a.app (.basic .orderUnique)).app (.basic .meetComm)
  have p := ((b.app (.basic .joinComm)).app (.basic .meetAbsorb)).app (.basic .joinAbsorb)
  have u : Judges (Γ.bind shape) (.var 0) shape := .here
  exact p.conv (.pi (shapeTyped Γ) (.ident (shapeTyped _) u (projectTyped u)))
    (.bind (.refl _) (.two (.refl _) (.two (.two joinPairBeta.symm (.refl _)) (.refl _))))
theorem retractionAt (ht : Judges Γ t shape) :
    Judges Γ (.two .app projectPath t) (.two .ident t (project t)) :=
  (projectPathTyped Γ).app ht

end RSTT.FlatParameters.Derivation.Triangle39
