import FlatParameters.GluingNames
import FlatParameters.GluingPaths

/-! The actual code path over the terminal endpoint. -/

namespace RSTT.FlatParameters.Directed
open TT
set_option maxRecDepth 22000
set_option maxHeartbeats 1800000

def evAt (a x : Expr) := Expr.bind .lam (a.fn (.univ 0)) (.two .app (.var 0) (x.wk 0))

theorem evBeta (a x f : Expr) :
    Conv (.two .app (evAt a x) f) (.two .app f x) := by
  refine Conv.trans .beta ?_
  rw [Expr.subst,Expr.sub_wk]
  exact .refl _

theorem familyOnBeta (c d i : Expr) :
    Conv (.two .app (familyOn c) (pointAt c d i)) (family c d i) := by
  refine Conv.trans .beta ?_
  rw [← sub_replace,sub_family]
  simp only [sub_replace,Expr.subst,Expr.sub_wk]
  have t := convFeed (Conv.fst (a:=product c) (x:=d) (y:=i))
    (Conv.snd (a:=product c) (x:=d) (y:=i)) (family (shift2 c) (.var 1) (.var 0))
  simp only [sub_family,sub,feed1,feed0,feed2] at t
  exact t

def codeAt (c d n i : Expr) := Expr.two .app (.one .fst n) (pointAt c d i)
def reads (c d n i : Expr) :=
  Expr.two .ap (evAt (product c) (pointAt c d i)) (.one .snd n)
def endPath (c d n : Expr) := concat 1 (.univ 0) (.one .fst (codeAt c d n hi))
  (family c d hi) c (reads c d n hi) (phi c d)
def codePath (p d n h : Expr) := path h (codeAt (.one .fst p) d n hi) p
  (endPath (.one .fst p) d n)

variable {Γ : Env} {c p n h i d : Expr}
variable (hc : Judges Γ c (.univ 0)) (hd : Judges Γ d (c.fn TT.cat)) (hn : Judges Γ n (names c))
include hc hd hn

theorem codeAtTyped (hi : Judges Γ i I) :
    Judges Γ (codeAt c d n i) TT.cat :=
  (Judges.fst hn).applyFn (pointAtTyped hc hd hi)

theorem readsTyped (hi : Judges Γ i I) :
    Judges Γ (reads c d n i) (.two .ident (.one .fst (codeAt c d n i)) (family c d i)) := by
  have x := pointAtTyped hc hd hi
  have dom := productTyped hc
  have t : Judges Γ (evAt (product c) (pointAt c d i))
      (((product c).fn (.univ 0)).fn (.univ 0)) := by
    have v := Judges.here (Γ:=Γ) (a:=(product c).fn (.univ 0))
    rw [wk_fn] at v
    exact .lam (dom.fn (.typeU 0)) (v.applyFn (x.wk _))
  have w := (dom.post (Categories.categoryTyped Γ) (Categories.objectsTyped _)).applyFn
    (Judges.fst hn)
  have e := t.ap w (familyOnTyped hc) (pathOfFiber hn)
  refine e.conv (.ident (.typeU 0) (.fst (codeAtTyped hc hd hn hi))
    (familyTyped hc hd hi)) (.two ?_ ((evBeta _ _ _).trans (familyOnBeta _ _ _)))
  exact (evBeta _ _ _).trans (.trans (.two (postBeta _ _ _ _) (.refl _))
    ((afterBeta _ _ _ _).trans .beta))

theorem endPathTyped :
    Judges Γ (endPath c d n) (.two .ident (.one .fst (codeAt c d n hi)) c) :=
  Judges.concat (.typeU 0) (.fst (codeAtTyped hc hd hn (.basic .hi)))
    (familyTyped hc hd (.basic .hi)) hc (readsTyped hc hd hn (.basic .hi)) (phiTyped hc hd)

omit hc hd hn in
theorem codePathTyped (hp : Judges Γ p TT.cat)
    (hd : Judges Γ d ((Expr.one .fst p).fn TT.cat))
    (hn : Judges Γ n (names (.one .fst p)))
    (hh : Judges Γ h SubtypeTest.subobject) :
    Judges Γ (codePath p d n h) (.two .ident (codeAt (.one .fst p) d n hi) p) :=
  pathTyped hh (codeAtTyped (.fst hp) hd hn (.basic .hi)) hp (endPathTyped (.fst hp) hd hn)

end RSTT.FlatParameters.Directed
