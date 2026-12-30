import FlatParameters.VertexEvaluation

/-! Evaluate the two branches at two possibly different ordinary
points. The common path in the comparison lift is kept throughout. -/
namespace RSTT.FlatParameters.Probes.Points
open TT Transpose Detection.Assembly
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
variable {Γ : Env} {p : List Expr} {x a b f k q d s z w : Expr}

theorem arm (hp : Point Γ p)
    (hx : Judges Γ x (.univ 0)) (ha : Judges Γ a (.univ 0)) (hb : Judges Γ b (.univ 0))
    (hf : Judges Γ f (x.fn a)) (hk : Judges Γ k (a.fn b))
    (hd : Judges Γ d (b.fn (.univ 0)))
    (hs : Judges Γ s (Display.sections x d (after x k f)))
    (hq : Judges Γ q (cubes p.length b))
    (hz : Judges Γ z (fiber (cubes p.length a) (act p.length a k) q))
    (hw : Judges Γ w (fiber (cubes p.length x) (act p.length x f) (.one .fst z))) :
    ∃ u, Judges Γ u (.two .app d (value p q)) := by
  have v := valueTyped hp (Judges.fst hw)
  have y := valueTyped hp (Judges.fst hz)
  have t := valueTyped hp hq
  obtain ⟨l,hl⟩ := over hp hx ha hf (.fst hz) hw
  obtain ⟨r,hr⟩ := over hp ha hb hk hq hz
  have h := hb.concat (hk.applyFn (hf.applyFn v)) (hk.applyFn y) t
    (hk.ap (hf.applyFn v) y hl) hr
  have e := h.conv (.ident hb ((hx.after hk hf).applyFn v) t)
    (.two (afterBeta _ _ _ _).symm (.refl _))
  have u := Display.sectionAt hs v
  have r := hb.transport ((hx.after hk hf).applyFn v) (Display.evalTyped hd)
    (d:=.two .app s (value p (.one .fst w))) (by rw [Display.evalBeta]; exact u) t e
  rw [Display.evalBeta] at r
  exact ⟨_, r⟩

theorem alongFace (hp : Point Γ p)
    (hx : Judges Γ x (.univ 0)) (ha : Judges Γ a (.univ 0)) (hb : Judges Γ b (.univ 0))
    (hf : Judges Γ f (x.fn a)) (hk : Judges Γ k (a.fn b))
    (hd : Judges Γ d (b.fn (.univ 0)))
    (hs : Judges Γ s (Display.sections x d (after x k f)))
    (hq : Judges Γ q (cubes p.length b))
    (hz : Judges Γ z (fiber (cubes p.length a) (act p.length a k) q)) :
    ∃ u, Judges Γ u
      ((fiber (cubes p.length x) (act p.length x f) (.one .fst z)).fn (.two .app d (value p q))) := by
  let v := fiber (cubes p.length x) (act p.length x f) (.one .fst z)
  have hv := fiberTyped (cubesTyped p.length hx) (cubesTyped p.length ha)
    (actTyped p.length hx hf) (.fst hz)
  have h := Judges.here (Γ:=Γ) (a:=v)
  have r := hz.wk v
  have t := hq.wk v
  have m := Display.sectionWk hs v
  unfold v at h
  simp only [wk_fiber,wk_act,wk_cubes,Expr.wk] at h r t
  rw [wk_after] at m
  have w := hp.wk v
  obtain ⟨u,hu⟩ := arm w (hx.wk v) (ha.wk v) (hb.wk v) (hf.wkFn v) (hk.wkFn v) (hd.wkFn v) m
    (by rw [List.length_map]; exact t) (by rw [List.length_map]; exact r)
    (by rw [List.length_map]; exact h)
  refine ⟨_, Judges.lam (t := u) hv ?_⟩
  rw [Expr.wk,value_wk]
  exact hu

end RSTT.FlatParameters.Probes.Points
