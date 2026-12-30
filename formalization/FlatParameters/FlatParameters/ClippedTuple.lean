import FlatParameters.ClippedList
import FlatParameters.Repack

/-! Packaging a head, a tail below that head and the head bound.
The two independent arguments admit paths by ordinary congruence. -/
namespace RSTT.FlatParameters.Probes.Clipped
open TT Probes.Descent Threshold Points Transpose
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

variable {Γ : Env} {u x y z : Expr} {n : Nat}

variable {t b c r : Expr}

def tuple (n : Nat) (u x t b : Expr) :=
  Expr.pack (sectionType (n+1) u) x (.pack (tailType n u x) t b)

theorem sub_tuple (s : Sub) (n : Nat) (u x t b : Expr) :
    sub s (tuple n u x t b) = tuple n (sub s u) (sub s x) (sub s t) (sub s b) := by
  simp only [tuple,sub,sub_sectionType,sub_tailType]

theorem wk_tuple (n : Nat) (u x t b : Expr) :
    (tuple n u x t b).wk 0 = tuple n (u.wk 0) (x.wk 0) (t.wk 0) (b.wk 0) := by
  simp only [wk_subst,sub_tuple]

theorem tupleTyped (hu : Judges Γ u eye) (hx : Judges Γ x eye)
    (ht : Judges Γ t (sectionType n x)) (hb : Judges Γ b (below x u)) :
    Judges Γ (tuple n u x t b) (sectionType (n+1) u) := by
  have a : Judges Γ (tailType n u x) (.univ 0) :=
    .sigma (sectionTyped n hx) ((belowTyped hx hu).wk _)
  refine .pack (sectionTyped (n+1) hu) hx ?_
  change Judges Γ _ (Expr.subst 0 x (tailType n (u.wk 0) (.var 0)))
  rw [at_head]
  refine .pack a ht ?_
  rw [Expr.sub_wk]
  exact hb

theorem proofUnique (hx : Judges Γ x eye) (hu : Judges Γ u eye)
    (hb : Judges Γ b (below x u)) (hc : Judges Γ c (below x u)) :
    ∃ s, Judges Γ s (.two .ident b c) := by
  have k : Judges (span 2) (evaluate (.basic .orderUnique) (.var 1) (.var 0))
      (.bind .pi (below (.var 1) (.var 0)) (.bind .pi ((below (.var 1) (.var 0)).wk 0)
        (.two .ident (.var 1) (.var 0)))) :=
    ((Judges.basic .orderUnique).app (coordinate (by decide))).app (coordinate (by decide))
  have a := k.replace (extendAt (extendAt (start Γ) hx) hu)
  rw [sub,sub,sub_wk,sub_below] at a
  have d := a.app hb
  rw [Expr.subst,Expr.sub_wk] at d
  have e := d.app hc
  change Judges _ _ (.two .ident (Expr.subst 0 c (b.wk 0)) c) at e
  rw [Expr.sub_wk] at e
  exact ⟨_,e⟩

def editProof (n : Nat) (u x t : Expr) :=
  Expr.bind .lam (below x u) (tuple n (u.wk 0) (x.wk 0) (t.wk 0) (.var 0))

theorem editProofBeta (n : Nat) (u x t b : Expr) :
    Conv (.two .app (editProof n u x t) b) (tuple n u x t b) := by
  apply Conv.trans .beta
  rw [← sub_replace,sub_tuple,sub_replace (u.wk 0),sub_replace (x.wk 0),sub_replace (t.wk 0),
    Expr.sub_wk,Expr.sub_wk,Expr.sub_wk]
  exact .refl _

theorem proofPath (hu : Judges Γ u eye) (hx : Judges Γ x eye)
    (ht : Judges Γ t (sectionType n x)) (hb : Judges Γ b (below x u))
    (hc : Judges Γ c (below x u)) :
    ∃ s, Judges Γ s (.two .ident (tuple n u x t b) (tuple n u x t c)) := by
  obtain ⟨_,e⟩ := proofUnique hx hu hb hc
  have f : Judges Γ (editProof n u x t) ((below x u).fn (sectionType (n+1) u)) := by
    unfold Expr.fn
    rw [wk_sectionType]
    have a := ht.wk (below x u)
    rw [wk_sectionType] at a
    exact .lam (belowTyped hx hu) (tupleTyped (hu.wk _) (hx.wk _) a .here)
  exact ⟨_,(f.ap hb hc e).conv
    (.ident (sectionTyped _ hu) (tupleTyped hu hx ht hb) (tupleTyped hu hx ht hc))
    (.two (editProofBeta ..) (editProofBeta ..))⟩

def editTail (n : Nat) (u x b : Expr) :=
  Expr.bind .lam (sectionType n x) (tuple n (u.wk 0) (x.wk 0) (.var 0) (b.wk 0))

theorem editTailBeta (n : Nat) (u x b t : Expr) :
    Conv (.two .app (editTail n u x b) t) (tuple n u x t b) := by
  apply Conv.trans .beta
  rw [← sub_replace,sub_tuple,sub_replace (u.wk 0),sub_replace (x.wk 0),sub_replace (b.wk 0),
    Expr.sub_wk,Expr.sub_wk,Expr.sub_wk]
  exact .refl _

theorem tailPath (hu : Judges Γ u eye) (hx : Judges Γ x eye)
    (ht : Judges Γ t (sectionType n x)) (hr : Judges Γ r (sectionType n x))
    (hb : Judges Γ b (below x u)) (hz : Judges Γ z (.two .ident t r)) :
    ∃ s, Judges Γ s (.two .ident (tuple n u x t b) (tuple n u x r b)) := by
  have f : Judges Γ (editTail n u x b) ((sectionType n x).fn (sectionType (n+1) u)) := by
    unfold Expr.fn
    rw [wk_sectionType]
    have a := Judges.here (Γ:=Γ) (a:=sectionType n x)
    rw [wk_sectionType] at a
    exact .lam (sectionTyped n hx) (tupleTyped (hu.wk _) (hx.wk _) a (hb.wk _))
  exact ⟨_,(f.ap ht hr hz).conv
    (.ident (sectionTyped _ hu) (tupleTyped hu hx ht hb) (tupleTyped hu hx hr hb))
    (.two (editTailBeta ..) (editTailBeta ..))⟩

end RSTT.FlatParameters.Probes.Clipped
