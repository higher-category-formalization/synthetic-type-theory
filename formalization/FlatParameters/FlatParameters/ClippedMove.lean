import FlatParameters.ClippedTuple

/-! Changing the current bound recomputes all remaining
coordinates. Transport the comparison with this whole family,
allowing arbitrary choices of the evidence for the new bound. -/
namespace RSTT.FlatParameters.Probes.Clipped
open TT Probes.Descent Threshold Points Transpose
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

variable {Γ : Env} {u x y z : Expr} {n : Nat}

variable {p : List Expr} {t b c w e : Expr}

def test (n : Nat) (u x t w : Expr) :=
  Expr.bind .pi (below x u)
    (.two .ident (w.wk 0) (tuple n (u.wk 0) (x.wk 0) (t.wk 0) (.var 0)))

theorem sub_test (s : Sub) (n : Nat) (u x t w : Expr) :
    sub s (test n u x t w) = test n (sub s u) (sub s x) (sub s t) (sub s w) := by
  simp only [test,sub,sub_wk,sub_below,sub_tuple]
  rfl

theorem testTyped (hu : Judges Γ u eye) (hx : Judges Γ x eye)
    (ht : Judges Γ t (sectionType n x)) (hw : Judges Γ w (sectionType (n+1) u)) :
    Judges Γ (test n u x t w) (.univ 0) := by
  have a := ht.wk (below x u)
  rw [wk_sectionType] at a
  have v := hw.wk (below x u)
  rw [wk_sectionType] at v
  exact .pi (belowTyped hx hu) (.ident (sectionTyped _ (hu.wk _)) v
    (tupleTyped (hu.wk _) (hx.wk _) a .here))

theorem initial (hu : Judges Γ u eye) (hx : Judges Γ x eye)
    (ht : Judges Γ t (sectionType n x)) (hb : Judges Γ b (below x u)) :
    ∃ z, Judges Γ z (test n u x t (tuple n u x t b)) := by
  have a := ht.wk (below x u)
  rw [wk_sectionType] at a
  obtain ⟨z,hz⟩ := proofPath (hu.wk _) (hx.wk _) a (hb.wk _) .here
  unfold test
  rw [wk_tuple]
  exact ⟨_,.lam (belowTyped hx hu) hz⟩

theorem runTest (hz : Judges Γ z (test n u x t w)) (hb : Judges Γ b (below x u)) :
    ∃ r, Judges Γ r (.two .ident w (tuple n u x t b)) := by
  have h := hz.app hb
  rw [Expr.subst,Expr.sub_wk,← sub_replace,sub_tuple,
    sub_replace (u.wk 0),sub_replace (x.wk 0),sub_replace (t.wk 0),
    Expr.sub_wk,Expr.sub_wk,Expr.sub_wk] at h
  exact ⟨_,h⟩

def fill (p : List Expr) (x : Expr) := value p (clipUnder p.length x)
def motiveAt (p : List Expr) (u w : Expr) :=
  test p.length (u.wk 0) (.var 0) (fill (p.map (Expr.wk 0)) (.var 0)) (w.wk 0)

theorem fillTyped (hp : Point Γ p) (hx : Judges Γ x eye) :
    Judges Γ (fill p x) (sectionType p.length x) :=
  valueTyped hp (clipUnderTyped p.length hx)

theorem motiveBeta (p : List Expr) (u w x : Expr) :
    Expr.subst 0 x (motiveAt p u w) = test p.length u x (fill p x) w := by
  unfold motiveAt fill
  rw [← sub_replace,sub_test,value_sub,sub_clipUnder,List.length_map,List.map_map,
    sub_replace (u.wk 0),sub_replace (w.wk 0),Expr.sub_wk,Expr.sub_wk]
  have h : sub (replaceAt 0 x) ∘ Expr.wk 0 = id := by
    funext a
    simp only [Function.comp_apply,sub_replace,Expr.sub_wk,id]
  rw [h,List.map_id]
  rfl

theorem motiveTyped (hp : Point Γ p) (hu : Judges Γ u eye)
    (hw : Judges Γ w (sectionType (p.length+1) u)) :
    Judges (Γ.bind eye) (motiveAt p u w) (.univ 0) := by
  have a := fillTyped (hp.wk eye) (Judges.here (Γ:=Γ) (a:=eye))
  rw [List.length_map] at a
  have v := hw.wk eye
  rw [wk_sectionType] at v
  exact testTyped (hu.wk eye) (Judges.here (a:=eye)) a v

theorem move (hp : Point Γ p) (hu : Judges Γ u eye)
    (hx : Judges Γ x eye) (hy : Judges Γ y eye)
    (hb : Judges Γ b (below x u)) (hc : Judges Γ c (below y u))
    (he : Judges Γ e (.two .ident x y)) :
    ∃ z, Judges Γ z (.two .ident (tuple p.length u x (fill p x) b)
      (tuple p.length u y (fill p y) c)) := by
  obtain ⟨t,ht⟩ := initial hu hx (fillTyped hp hx) hb
  have hw := tupleTyped hu hx (fillTyped hp hx) hb
  have k := (Judges.basic .interval).transport hx (motiveTyped hp hu hw)
    (d:=t) (by rw [motiveBeta]; exact ht) hy he
  rw [motiveBeta] at k
  exact runTest k hc

end RSTT.FlatParameters.Probes.Clipped
