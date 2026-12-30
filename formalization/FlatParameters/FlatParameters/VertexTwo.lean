import FlatParameters.VertexEither

/-! A simplex comparison can be read with one orientation at one
point and the opposite orientation at another point. -/

namespace RSTT.FlatParameters.Probes.Points
open TT LICS.Mode Transpose Comparison
set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
def up := leF Form.I Derivation.GluingHorn.meet 0
def down := geF Form.I Derivation.GluingHorn.meet 0
def face (x : Expr) := Expr.bind .lam x (.one .snd (.var 0))

theorem upTyped (Γ : Env) : Judges Γ up (B.fn (.univ 0)) := closed (TT.checked 85 rfl) Γ
theorem downTyped (Γ : Env) : Judges Γ down (B.fn (.univ 0)) := closed (TT.checked 85 rfl) Γ

theorem faceL (Γ : Env) : Judges Γ (face X) (Display.sections X up (after X π jL)) := by
  have h := Judges.snd (Judges.here (Γ:=Γ) (a:=X))
  have t := Display.sectionBodyTyped (upTyped Γ) ((XTyped Γ).after (projectionTyped Γ) (jLTyped Γ))
  exact .lam (XTyped _) (h.conv t ((Derivation.conversion _ _ 80).get (by decide +kernel)).down)

theorem faceR (Γ : Env) : Judges Γ (face Y) (Display.sections Y down (after Y π jR)) := by
  have h := Judges.snd (Judges.here (Γ:=Γ) (a:=Y))
  have t := Display.sectionBodyTyped (downTyped Γ) ((YTyped Γ).after (projectionTyped Γ) (jRTyped Γ))
  exact .lam (YTyped _) (h.conv t ((Derivation.conversion _ _ 80).get (by decide +kernel)).down)

def reading (a b : Expr) := disjoin (.two .app up a) (.two .app down b)

variable {Γ : Env} {p l : List Expr} {x q z w t : Expr} {n : Nat}

theorem twoPoints (hp : Point Γ p) (hl : Point Γ l) (len : p.length = l.length)
    (hq : Judges Γ q (cubes p.length B))
    (hz : Judges Γ z (fiber (cubes p.length V) (act p.length V π) q))
    (hw : Judges Γ w (uniform p.length (.one .fst z))) :
    ∃ d, Judges Γ d (reading (value p q) (value l q)) := by
  have b := BTyped Γ
  have a := VTyped Γ
  have f := projectionTyped Γ
  have hq' := hq
  have hz' := hz
  rw [len] at hq' hz'
  obtain ⟨u,hu⟩ := alongFace hp (XTyped _) a b (jLTyped _) f (upTyped _) (faceL _) hq hz
  obtain ⟨v,hv⟩ := alongFace hl (YTyped _) a b (jRTyped _) f (downTyped _) (faceR _) hq' hz'
  have d := fiberTyped (cubesTyped p.length (XTyped _)) (cubesTyped p.length a)
    (actTyped p.length (XTyped _) (jLTyped _)) (.fst hz)
  have e := fiberTyped (cubesTyped p.length (YTyped _)) (cubesTyped p.length a)
    (actTyped p.length (YTyped _) (jRTyped _)) (.fst hz)
  rw [← len] at hv
  exact move d e ((upTyped Γ).applyFn (valueTyped hp hq))
    ((downTyped Γ).applyFn (valueTyped hl hq')) hu hv hw

theorem compareValues (hp : Point Γ p) (hl : Point Γ l) (len : p.length = l.length)
    (r : Units Γ) (hx : Judges (Γ.lock flat) x (.univ 0))
    (e : Tests r x) (hq : Judges (Γ.lock flat) q (x.fn B))
    (ht : Judges (Γ.lock flat) t (cubes p.length x)) :
    ∃ d, Judges Γ d (reading (.two .app q (value p t)) (.two .app q (value l t))) := by
  obtain ⟨z,w,hz,hw⟩ := throughSimplex r hx e hq p.length ht
  have u := (actTyped p.length hx hq).applyFn ht
  obtain ⟨d,hd⟩ := twoPoints hp hl len u.fromLock hz.fromLock hw.fromLock
  have t' := ht.fromLock
  rw [len] at t'
  have a := (upTyped Γ).applyFn (hq.fromLock.applyFn (valueTyped hp ht.fromLock))
  have b := (downTyped Γ).applyFn (hq.fromLock.applyFn (valueTyped hl t'))
  have l' := actValue l x q t
  rw [← len] at l'
  exact ⟨_,hd.conv (.trunc (.sum a b))
      (.one (.two (.two (.refl _) (actValue _ _ _ _)) (.two (.refl _) l')))⟩

end RSTT.FlatParameters.Probes.Points
