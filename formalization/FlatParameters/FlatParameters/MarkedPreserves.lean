import FlatParameters.MarkedData

/-! A preservation witness is a proposition by dependent function
extensionality over lines, sections and source markings. The only
pointwise uniqueness used is that of the target edge predicate. -/
namespace RSTT.FlatParameters.Derivation.MarkedNames
open TT Products
open Categories (names)
open GlueLift (Preserves)
open RelativeGluing (Map)
set_option maxRecDepth 32000
set_option maxHeartbeats 4900000
variable {Γ : Env} {n : Nat} {x a b f u v p : Expr}

namespace Lines
open TT.Form TT.Induction Disjunction
open Promotion.DiagramTest (P isLocalProp pTyped localProp)
open GlueLift (markMap mapType preserves)
open RelativeGluing (rows specialize)
open GluingHorn (mapTo fe)

def extensional (n : Nat) := all (U n) fun x => all (arr x (U 0)) fun a =>
  let t := all x (app a)
  all t fun u => all t fun v => arr (Relative.links x u v) (eq u v)
def result (n : Nat) (i m : Form) := RelativeGluing.graph n all fun x a b f => mere (markMap i m x a b f)
def rule (n : Nat) := arr fe (arr (extensional n)
  (all (U 0) fun i => all (mapType i) fun m => arr (isLocalProp i m) (result n i m)))

def proof (n : Nat) :=
  lam fe fun h => lam (extensional n) fun ext =>
  lam (U 0) fun i => lam (mapType i) fun m => lam (isLocalProp i m) fun p =>
  RelativeGluing.graph n lam fun x a b f =>
    let marks := markMap i m x a b f
    let test := fun v => preserves i (mapTo i a v) (mapTo i f v)
      (app m (mapTo i a v)) (app m (mapTo i b v))
    let line := arr i x
    lam marks fun u => lam marks fun w =>
      five ext line (lam line test) u w (lam line fun v =>
        let d := mapTo i a v
        let e := mapTo i b v
        let source := fun t => two m d t
        let target := fun t => two m e (GlueLift.project i (mapTo i f v) t)
        let r := rows i d
        five h r (lam r fun t => arr (source t) (target t)) (app u v) (app w v)
          (lam r fun t =>
            five h (source t) (lam (source t) fun _ => target t) (two u v t) (two w v t)
              (lam (source t) fun z =>
                four p e (GlueLift.project i (mapTo i f v) t) (three u v t z) (three w v t z))))

theorem proof0 : Every .empty (proof 0 0) (rule 0 0) :=
  validate (by unfold accepts; decide +kernel)
theorem proof1 : Every .empty (proof 1 0) (rule 1 0) :=
  validate (by unfold accepts; decide +kernel)

def ext (n : Nat) := if n = 0 then extProof.read else Mixed.ext 0
def term (n : Nat) := Expr.two .app
  (evaluate (evaluate (proof n 0) extProof.read (ext n)) (I 0) (P 0))
  (LocalSelection.raw Selection.localProof)

theorem extTyped (Γ : Env) (n : Nat) (hn : n ≤ 1) : Judges Γ (ext n) (extensional n 0) := by
  have h : n = 0 ∨ n = 1 := by omega
  rcases h with rfl|rfl
  · exact functionExtensionality Γ 0
  · exact Mixed.extTyped Γ 0

theorem termTyped (Γ : Env) (n : Nat) (hn : n ≤ 1) :
    Judges Γ (term n) (GlueLift.arrows n (Test.prop GlueLift.preservesBody)) := by
  have h : n = 0 ∨ n = 1 := by omega
  have d : Every .empty (proof n 0) (rule n 0) := by
    rcases h with rfl|rfl
    · exact proof0
    · exact proof1
  have k := ((specialize d Γ).app (functionExtensionality Γ 0)).app (extTyped Γ n hn)
  have l := (k.app (.basic .interval)).app (pTyped Γ)
  rcases h with rfl|rfl <;> exact l.app (localProp Γ)

end Lines

def preserves (n : Nat) (x a b f : Expr) := evaluate (evaluate (Lines.term n) x a) b f

variable (hn : n ≤ 1) (hx : Judges Γ x (.univ n))
    (ha : Judges Γ a (x.fn (.univ 0))) (hb : Judges Γ b (x.fn (.univ 0)))
    (hf : Judges Γ f (Map x a b))
include hn hx ha hb hf

theorem preservesTyped :
    Judges Γ (preserves n x a b f) (Test.prop (Preserves x a b f)) := by
  have h := GlueLift.applyGraph (Lines.termTyped Γ n hn) hx ha hb hf
  rw [Test.sub_prop] at h
  exact h

end RSTT.FlatParameters.Derivation.MarkedNames
