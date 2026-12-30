import FlatParameters.SingletonMapRule
import FlatParameters.Diagram38VerticalTests

/-! Every map over a base with pointwise constant lines preserves local edges when the fibers are Rezk, the families are inner and the target admits coherent local lifts. -/
namespace RSTT.FlatParameters.Derivation.SingletonMap
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (rows arrow product familyMap)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 32000
set_option maxHeartbeats 2300000
set_option pp.maxSteps 1200

open RelativeGluing (Map)
open Diagram38.Interval (X centerTyped walkTyped xTyped)
variable {Γ : Env} {x c p a b h r i t j w u v : Expr}

def operation (x p a b h r i t j w : Expr) :=
  evaluate (evaluate (evaluate (evaluate (evaluate specialized x a) b h)
    p (Realization.inferAt x i)) r (Realization.inferAt x j)) t w

theorem stationaryTyped (hx : Judges Γ x (.univ 1)) (hp : Judges Γ p (Base.lines x))
    (ha : Judges Γ a (x.fn (.univ 0))) (hb : Judges Γ b (x.fn (.univ 0)))
    (hh : Judges Γ h (Map x a b))
    (hr : Judges Γ r (Categories.pointRezk x a)) (hi : Judges Γ i (Triangle.inner x a))
    (ht : Judges Γ t (Categories.pointRezk x b)) (hj : Judges Γ j (Triangle.inner x b))
    (hw : Judges Γ w (Categories.coherent x b)) :
    Judges Γ (operation x p a b h r i t j w) (GlueLift.Preserves x a b h) := by
  have q := ((opened hx ha hb hh).applyFn hp).applyFn (Realization.inferTyped hx ha hi)
  exact (((q.applyFn hr).applyFn (Realization.inferTyped hx hb hj)).applyFn ht).applyFn hw

theorem automatic (hx : Judges Γ x (.univ 1)) (hc : Judges Γ c x)
    (hp : Judges Γ p (Base.walk x c))
    (ha : Judges Γ a (x.fn (.univ 0))) (hb : Judges Γ b (x.fn (.univ 0)))
    (hh : Judges Γ h (Map x a b))
    (hu : Judges Γ u (Categories.four x a)) (hv : Judges Γ v (Categories.four x b)) :
    ∃ k, Judges Γ k (GlueLift.Preserves x a b h) := by
  have q := Categories.tailTyped hu
  have z := Categories.tailTyped hv
  have y := Categories.tailTyped z
  exact ⟨_,stationaryTyped hx (Base.deriveTyped hx hc hp) ha hb hh q.fst
    (Triangle.promoteTyped hx ha (Categories.tailTyped q).fst) z.fst
    (Triangle.promoteTyped hx hb y.fst) (Categories.tailTyped y)⟩

theorem interval (ha : Judges Γ a (X.fn (.univ 0))) (hb : Judges Γ b (X.fn (.univ 0)))
    (hh : Judges Γ h (Map X a b))
    (hu : Judges Γ u (Categories.four X a)) (hv : Judges Γ v (Categories.four X b)) :
    ∃ k, Judges Γ k (GlueLift.Preserves X a b h) :=
  automatic (xTyped Γ) (centerTyped Γ) (walkTyped Γ) ha hb hh hu hv

open Categories (names)
open Diagram38 (arrowType R)

theorem named (ha : Judges Γ a (X.fn (.univ 0)))
    (hb : Judges Γ b (X.fn (.univ 0)))
    (hh : Judges Γ h (Map X a b))
    (hu : Judges Γ u (names X a)) (hv : Judges Γ v (names X b)) :
    ∃ k, Judges Γ k (GlueLift.Preserves X a b h) := by
  obtain ⟨_,t⟩ := Diagram38.testsOfName (xTyped _) ha hu
  obtain ⟨_,q⟩ := Diagram38.testsOfName (xTyped _) hb hv
  exact interval ha hb hh t q

theorem marked (ha : Judges Γ a (X.fn (.univ 0)))
    (hb : Judges Γ b (X.fn (.univ 0)))
    (hh : Judges Γ h (Map X a b))
    (hu : Judges Γ u (names X a)) (hv : Judges Γ v (names X b)) :
    ∃ k, Judges Γ k (MarkedNames.data X a b h) := by
  obtain ⟨k,hk⟩ := named ha hb hh hu hv
  exact ⟨_,MarkedNames.packTyped (by decide) (xTyped _) ha hb hh hu hv hk⟩

theorem complete (hr : Judges Γ r (X.fn arrowType))
    (hu : Judges Γ u (names X (Diagram38.source X r)))
    (hv : Judges Γ v (names X (Diagram38.dest X r))) :
    ∃ k, Judges Γ k (Diagram38.target X) ∧ Conv (.one .fst k) r := by
  have hx := xTyped Γ
  obtain ⟨k,hk⟩ := marked (Diagram38.sourceTyped hx hr) (Diagram38.destTyped hx hr)
    (Diagram38.arrowTyped hx hr) hu hv
  exact ⟨_,Diagram38.packTyped hx hr hk,.fst⟩

theorem evalRecord (x a b h : Expr) : Conv (Display.eval (R x a b h))
    (Diagram38.record (Display.eval a) (Display.eval b) (Display.eval h)) := by
  unfold Display.eval
  simp only [wk_subst,Diagram38.sub_R]
  exact Diagram38.RBeta _ _ _ _ _

theorem etaNames (ha : Judges Γ a (X.fn (.univ 0))) (hb : Judges Γ b (X.fn (.univ 0)))
    (hu : Judges Γ u (names X a)) (he : Conv b (.bind .lam X (Display.eval a))) :
    ∃ v, Judges Γ v (names X b) := by
  have hx := xTyped Γ
  have p := (Judges.piEta ha).conv (.ident (hx.fn (.typeU 0)) hb ha) (.two he.symm (.refl _))
  exact ⟨_,FamilyPaths.alongTyped (by decide) hx ha hb hu
    ((hx.fn (Judges.typeU 0)).reverse hb ha p)⟩

/-- Form an arrow diagram directly from two names and a map, retaining the given map. -/
theorem present (ha : Judges Γ a (X.fn (.univ 0)))
    (hb : Judges Γ b (X.fn (.univ 0)))
    (hh : Judges Γ h (Map X a b))
    (hu : Judges Γ u (names X a)) (hv : Judges Γ v (names X b)) :
    ∃ k, Judges Γ k (Diagram38.target X) ∧ Conv (.one .fst k) (R X a b h) := by
  have hx := xTyped Γ
  have hr := Diagram38.RTyped hx ha hb hh
  have e := evalRecord X a b h
  obtain ⟨_,p⟩ := etaNames ha (Diagram38.sourceTyped hx hr) hu
    (.bind (.refl _) (.trans (.one e) .fst))
  obtain ⟨_,q⟩ := etaNames hb (Diagram38.destTyped hx hr) hv
    (.bind (.refl _) (.trans (.one (.one e)) (.trans (.one .snd) .fst)))
  exact complete hr p q

end RSTT.FlatParameters.Derivation.SingletonMap
