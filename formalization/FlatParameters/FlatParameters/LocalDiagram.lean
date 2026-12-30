import FlatParameters.LocalTest

/-! Apply closure to the underlying family of a category-valued
diagram in an unrestricted telescope. -/

namespace RSTT.FlatParameters.Directed
open TT Categories
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

def decoded (c d : Expr) :=
  Expr.bind .lam c (.one .fst (.two .app (d.wk 0) (.var 0)))

theorem combinedBeta (c d i : Expr) :
    Conv (combined c (decoded c d) (condition i)) (family c d i) := by
  have u : Conv (Display.total c (decoded c d)) (total c d) :=
    .bind (.refl _) (Ext.familyBeta _ _)
  have v : Conv (Display.fst c (decoded c d)) (project c d) := .bind u (.refl _)
  unfold combined Display.over
  rw [← Display.wk_total,← Display.wk_fst]
  have q : Conv (fiber ((Display.total c (decoded c d)).wk 0)
      ((Display.fst c (decoded c d)).wk 0) (.var 0))
      (fiber ((total c d).wk 0) ((project c d).wk 0) (.var 0)) :=
    .bind (convWk u) (.two (.two (convWk (convWk v)) (.refl _)) (.refl _))
  exact .bind (.refl _) (.bind (.refl _) (convWk q))

variable {Γ : Env} {c d p i w h l : Expr}

theorem diagramAt (hd : Judges Γ d (c.fn TT.cat)) :
    Judges (Γ.bind c) (Display.eval d) TT.cat := by
  have v := (hd.wkFn c).applyFn .here
  rw [Expr.constant_wk TT.cat_typed.scope] at v
  exact v

theorem decodedTyped (hc : Judges Γ c U) (hd : Judges Γ d (c.fn TT.cat)) :
    Judges Γ (decoded c d) (c.fn U) := .lam hc (.fst (diagramAt hd))

def underDiagram (c d w : Expr) :=
  Expr.bind .lam c (.two .app (w.wk 0) (Display.eval d))

theorem underDiagramTyped (hc : Judges Γ c U) (hd : Judges Γ d (c.fn TT.cat))
    (hh : Judges Γ h (U.fn U))
    (hw : Judges Γ w (Display.sections TT.cat h TT.objects)) :
    Judges Γ (underDiagram c d w) (Display.sections c h (decoded c d)) := by
  have t := Display.sectionWk hw c
  rw [Expr.constant_wk TT.cat_typed.scope,Expr.closed_wk _ 0 (objectsTyped .empty).scope] at t
  have a := Display.sectionAt t (diagramAt hd)
  have q : Conv (.two .app TT.objects (Display.eval d)) (.one .fst (Display.eval d)) := .beta
  exact .lam hc (a.conv (Display.sectionBodyTyped hh (decodedTyped hc hd))
    (.two (.refl _) (q.trans (Ext.familyBeta _ _).symm)))

def onFamily (p d i w l : Expr) :=
  let c := Expr.one .fst p
  let a := Expr.two .app (evaluate l c (decoded c d)) (condition i)
  evaluate a (.two .app w p) (underDiagram c d w)

theorem onFamilyTyped (hp : Judges Γ p TT.cat)
    (hd : Judges Γ d ((Expr.one .fst p).fn TT.cat)) (hi : Judges Γ i I)
    (hh : Judges Γ h (U.fn U)) (hl : Judges Γ l (law h))
    (hw : Judges Γ w (Display.sections TT.cat h TT.objects)) :
    Judges Γ (onFamily p d i w l) (.two .app h (family (.one .fst p) d i)) := by
  have b := (Display.sectionAt hw hp).conv (hh.applyFn (.fst hp))
    (.two (.refl _) .beta)
  have k : Judges Γ (condition i) U := .ident (.basic .interval) hi (.basic .lo)
  have r := specialize hl (.fst hp) (decodedTyped (.fst hp) hd) k
  have e := (r.applyFn b).applyFn (underDiagramTyped (.fst hp) hd hh hw)
  exact e.conv (hh.applyFn (familyTyped (.fst hp) hd hi)) (.two (.refl _) (combinedBeta _ _ _))

def onProduct (p w l : Expr) :=
  Expr.bind .lam (product (.one .fst p))
    (onFamily (p.wk 0) (.one .fst (.var 0)) (.one .snd (.var 0)) (w.wk 0) (l.wk 0))

theorem sub_law (s : Sub) (h : Expr) : sub s (law h) = law (sub s h) := by
  simp only [law,sub,sub_atBase,sub_wk]; rfl

theorem onProductTyped (hp : Judges Γ p TT.cat)
    (hh : Judges Γ h (U.fn U)) (hl : Judges Γ l (law h))
    (hw : Judges Γ w (Display.sections TT.cat h TT.objects)) :
    Judges Γ (onProduct p w l) (Display.sections (product (.one .fst p)) h
      (familyOn (.one .fst p))) := by
  let x := product (.one .fst p)
  have a := hp.wk x
  rw [Expr.constant_wk TT.cat_typed.scope] at a
  have z := Judges.here (Γ:=Γ) (a:=x)
  change Judges _ _ (.bind .sigma (((Expr.one .fst p).fn TT.cat).wk 0) I) at z
  rw [wk_fn,Expr.constant_wk TT.cat_typed.scope] at z
  have r := hl.wk x
  rw [wk_subst (law h),sub_law,← wk_subst] at r
  have t := Display.sectionWk hw x
  rw [Expr.constant_wk TT.cat_typed.scope,Expr.closed_wk _ 0 (objectsTyped .empty).scope] at t
  have e := onFamilyTyped a (.fst z) (.snd z) (hh.wkFn _) r t
  exact .lam (productTyped (.fst hp))
    (e.conv (Display.sectionBodyTyped hh (familyOnTyped (.fst hp)))
      (.two (.refl _) (Ext.familyBeta _ _).symm))

end RSTT.FlatParameters.Directed
