import FlatParameters.Diagram38Interval
import FlatParameters.Diagram38

/-! Invertibility of the specified composite, including the comparison
between flat of a composite and the composite of flat maps. -/
namespace RSTT.FlatParameters.Derivation.Diagram38.Projection
open TT LICS.Mode
set_option maxRecDepth 34000
set_option maxHeartbeats 5800000
variable {Γ : Env} {a b c f g h p q : Expr} {i j k : Nat}

theorem compose (ha : Judges Γ a (.univ i)) (hb : Judges Γ b (.univ j)) (hc : Judges Γ c (.univ k))
    (hf : Judges Γ f (a.fn b)) (hg : Judges Γ g (b.fn c))
    (hp : Judges Γ p (invertible a b f)) (hq : Judges Γ q (invertible b c g)) :
    ∃ t, Judges Γ t (invertible a c (after a g f)) := by
  have r := Equiv.composeTyped ha hb hc (packEquiv ha hb hf hp) (packEquiv hb hc hg hq)
  have e := equivProof r
  refine ⟨_,e.conv (invertibleTyped ha hc (ha.after hg hf))
    (GluingHorn.mapCongr (.refl _) (.refl _) ?_)⟩
  exact .trans .fst (afterCongr a .fst .fst)

theorem along (ha : Judges Γ a (.univ i)) (hb : Judges Γ b (.univ i))
    (hf : Judges Γ f (a.fn b)) (hg : Judges Γ g (a.fn b))
    (hp : Judges Γ p (invertible a b f)) (hq : Judges Γ q (.two .ident f g)) :
    ∃ t, Judges Γ t (invertible a b g) := by
  have u := Judges.here (Γ:=Γ) (a:=a.fn b)
  rw [wk_fn] at u
  have k := invertibleTyped (ha.wk _) (hb.wk _) u
  have v := (ha.fn hb).transport hf k (by rw [equivBody]; exact hp) hg hq
  rw [equivBody] at v
  exact ⟨_,v⟩

def compare (a g f : Expr) :=
  after (.one .flat a) (.one .mapFlat g) (.one .mapFlat f)
def merged (a g f : Expr) := Expr.one .mapFlat (after a g f)

theorem computes (a g f x : Expr) :
    Conv (FlatPi.app (compare a g f) x) (FlatPi.app (merged a g f) x) :=
  .trans (afterBeta _ _ _ _) (.trans (twiceFlatBeta _ _ _)
    (.symm (.trans .mapFlat (.one (afterBeta _ _ _ _)))))

theorem agrees (ha : Judges (Γ.lock flat) a (.univ i))
    (hc : Judges (Γ.lock flat) c (.univ i))
    (hf : Judges (Γ.lock flat) f (a.fn b)) (hg : Judges (Γ.lock flat) g (b.fn c)) :
    ∃ t, Judges Γ t (.two .ident (compare a g f) (merged a g f)) := by
  have x := Judges.flat ha
  have y := Judges.flat hc
  have l := x.after (Judges.mapFlat hg) (Judges.mapFlat hf)
  have r := Judges.mapFlat (ha.after hg hf)
  have h := Judges.ident (y.wk (.one .flat a))
    ((l.wkFn _).applyFn .here) ((r.wkFn _).applyFn .here)
  have z := Judges.introFlat (Judges.top (Γ:=Γ) (a:=a) (bottom flat))
  have w : (compare a g f).wk 0 = compare (a.wk 0) (g.wk 0) (f.wk 0) := wk_after _ _ _
  have v : (merged a g f).wk 0 = merged (a.wk 0) (g.wk 0) (f.wk 0) := by
    rw [merged,Expr.wk,wk_after]; rfl
  have m := (Judges.mapFlat (ha.after hg hf)).wk a flat
  have e : Judges (Γ.snoc flat a) (.two .app ((merged a g f).wk 0) (.one .introFlat (.var 0)))
      (.one .flat (c.wk 0)) := by
    rw [wk_fn] at m
    exact m.applyFn z
  have j : Judges (Γ.snoc flat a) (.two .app ((compare a g f).wk 0) (.one .introFlat (.var 0)))
      (.one .flat (c.wk 0)) := by
    have k := l.wk a flat
    rw [wk_fn] at k
    exact k.applyFn z
  have beta : Conv (FlatPi.app ((compare a g f).wk 0) (.var 0))
      (FlatPi.app ((merged a g f).wk 0) (.var 0)) := by
    rw [w,v]
    exact computes _ _ _ _
  have p := (Judges.refl e).conv (.ident (.flat (hc.wkLock a flat)) j e)
    (.two beta.symm (.refl _))
  have u : ∃ t, Judges Γ t (Ext.hom (.one .flat a) (compare a g f) (merged a g f)) := by
    refine ⟨_,Descent.onPoints (t:=.one .refl (FlatPi.app ((merged a g f).wk 0) (.var 0))) ha h ?_⟩
    have k (u : Expr) : sub boxTop (u.wk 0) = u.wk 0 := branch_wk u
    simp only [branch,sub,k]
    exact p
  obtain ⟨_,t⟩ := u
  exact ⟨_,Ext.bodyTyped x (y.wk _) l r t⟩

end RSTT.FlatParameters.Derivation.Diagram38.Projection
