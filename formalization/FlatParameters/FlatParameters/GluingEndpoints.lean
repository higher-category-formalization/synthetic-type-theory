import FlatParameters.DirectedGluing
import FlatParameters.GluingEquivalences
import FlatParameters.PullSubstitution

/-! Specialize the endpoint equivalences to Axiom 2, then take the
terminal univalence path in the small universe. -/

namespace RSTT.FlatParameters.Directed
open TT Derivation
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

def endpoint : Bool → Expr
  | false => lo
  | true => hi

def value : Bool → Expr → Expr → Expr
  | false, a, _ => a
  | true, _, b => b

def endType (r : Bool) :=
  Expr.bind .pi (.univ 0) (.bind .pi (.univ 0) (.bind .pi ((Expr.var 1).fn (.var 0))
    (equivType (glue (.var 2) (.var 1) (.var 0) (endpoint r)) (value r (.var 2) (.var 1)))))

def prelude (t : Expr) := evaluate (evaluate (shift 0 t)
  (shift 0 extProof.read) (qinvRule 0).read) I lo

def endProof : Bool → Expr
  | false => .two .app (prelude Derivation.Directed.zeroProof.read) (.basic .intervalSet)
  | true => evaluate (evaluate (prelude Derivation.Directed.oneProof.read) hi (.basic .empty))
      (.basic .apart) (.basic (.emptyElim 0))

theorem endTyped (Γ : Env) (r : Bool) : Judges Γ (endProof r) (endType r) := by
  cases r with
  | false =>
    have q := (Derivation.Directed.zeroChecked.closed 0 Γ).app (functionExtensionality Γ 0)
    have p := ((q.app (qinv Γ 0)).app (.basic .interval)).app (.basic .lo)
    exact p.app (.basic .intervalSet)
  | true =>
    have q := (Derivation.Directed.oneChecked.closed 0 Γ).app (functionExtensionality Γ 0)
    have p := ((q.app (qinv Γ 0)).app (.basic .interval)).app (.basic .lo)
    have k := (p.app (.basic .hi)).app (.basic .empty)
    exact (k.app (.basic .apart)).app (.basic (.emptyElim 0))

def equivalence (r : Bool) (a b f : Expr) :=
  Expr.two .app (evaluate (endProof r) a b) f

theorem sub_value (s : Sub) (r : Bool) (a b : Expr) :
    sub s (value r a b) = value r (sub s a) (sub s b) := by cases r <;> rfl

theorem sub_endpoint (s : Sub) (r : Bool) : sub s (endpoint r) = endpoint r := by
  cases r <;> rfl

theorem sub_equivalence (s : Sub) (r : Bool) (a b f : Expr) :
    sub s (equivalence r a b f) = equivalence r (sub s a) (sub s b) (sub s f) := by
  simp only [equivalence,evaluate,sub,constSub s (endTyped .empty r)]

private theorem eraseSub (a x : Expr) : sub (replaceAt 0 x) (a.wk 0) = a := by
  rw [sub_replace,Expr.sub_wk]

variable {Γ : Env} {a b c d f : Expr}
theorem equivalenceTyped (r : Bool) (ha : Judges Γ a (.univ 0))
    (hb : Judges Γ b (.univ 0)) (hf : Judges Γ f (a.fn b)) :
    Judges Γ (equivalence r a b f) (equivType (glue a b f (endpoint r)) (value r a b)) := by
  have e := (endTyped Γ r).app ha
  simp only [← sub_replace,sub,sub_fn,sub_equivType,sub_glue,sub_endpoint,sub_value] at e
  have h := e.app hb
  change Judges _ _ (Expr.subst 0 b (.bind .pi ((a.wk 0).fn (.var 0))
    (equivType (glue ((a.wk 0).wk 0) (.var 1) (.var 0) (endpoint r))
      (value r ((a.wk 0).wk 0) (.var 1))))) at h
  simp only [← sub_replace,sub,sub_fn,sub_equivType,sub_glue,sub_value,sub_endpoint,
    sub_wk,eraseSub] at h
  have t := h.app hf
  change Judges _ _ (Expr.subst 0 f (equivType (glue (a.wk 0) (b.wk 0) (.var 0) (endpoint r))
    (value r (a.wk 0) (b.wk 0)))) at t
  rw [← sub_replace,sub_equivType,sub_glue,sub_value,sub_endpoint] at t
  simp only [sub_replace,Expr.sub_wk] at t
  exact t

def atEnd (r : Bool) (c d : Expr) := equivalence r (total c d) c (project c d)
def phi (c d : Expr) := inverseTerm (.two .ua (family c d hi) c) (atEnd true c d)

theorem sub_phi (s : Sub) (c d : Expr) :
    sub s (phi c d) = phi (sub s c) (sub s d) := by
  simp only [phi,inverseTerm,chosen,sub,sub_family,atEnd,sub_equivalence,sub_total,sub_project]

variable (hc : Judges Γ c (.univ 0)) (hd : Judges Γ d (c.fn TT.cat))
include hc hd

theorem initialTyped : Judges Γ (atEnd false c d) (equivType (family c d lo) (total c d)) :=
  equivalenceTyped false (totalTyped hc hd) hc (projectTyped hc hd)

theorem terminalTyped : Judges Γ (atEnd true c d) (equivType (family c d hi) c) :=
  equivalenceTyped true (totalTyped hc hd) hc (projectTyped hc hd)

theorem phiTyped : Judges Γ (phi c d) (.two .ident (family c d hi) c) :=
  inverseAt (Canonical.univalence (familyTyped hc hd (.basic .hi)) hc) (terminalTyped hc hd)

theorem phiComputes :
    Judges Γ (counitPath (.two .ua (family c d hi) c) (atEnd true c d))
      (.two .ident (.two .app (idToEquiv 0 (family c d hi) c) (phi c d)) (atEnd true c d)) :=
  rightLaw (Canonical.univalence (familyTyped hc hd (.basic .hi)) hc) (terminalTyped hc hd)

end RSTT.FlatParameters.Directed
