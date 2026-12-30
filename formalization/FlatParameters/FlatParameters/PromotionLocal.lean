import FlatParameters.PromotionAt

/-! The horizontal transport is the terminal value of the specified
family of local lifts. No truncated choice of edges is used. -/

namespace RSTT.FlatParameters.Derivation.Promotion
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 24000
set_option maxHeartbeats 4500000

def horizontal (d j l : Form) := lam I fun i => two d (app l i) j
def rows (d : Form) :=
  all I fun j => all (arr I I) fun l => TT.hasLocal (horizontal d j l)

def select (d w : Form) := lam I fun j => lam (arr I I) fun l =>
  lam (app (horizontal d j l) lo) fun x => app (fst (three w j l x)) hi
def endValues (d : Form) := all I fun j => all (arr I I) fun l =>
  arr (app (horizontal d j l) lo) (app (horizontal d j l) hi)

def literalUnit (d w : Form) := constantLaw I d (select d w)

namespace Input

def d := domain I 0
def h := rows (free 0) 1
def t := select (free 0) (free 1) 2
def z := endValues (free 0) 2
def goal := across I lo hi (free 0) 2
def u := literalUnit (free 0) (free 1) 2

def a := two (free 0) (free 2) (free 2) 3
def c := constLine I (free 2)
def arg := app (horizontal (free 0) (free 2) c) lo 4
def val := app (horizontal (free 0) (free 2) c) hi 4
def X := two (free 0) (free 2) (free 2) 4
def functorCode := two (select (free 0) (free 1)) (free 2) c 4

def stage (Γ : Env) := (Γ.bind d).bind h

theorem dTyped (Γ : Env) : Judges Γ d (.univ 1) :=
  ofOld (g:=[]) (TT.checked 140 rfl) Extends.empty
theorem hTyped (Γ : Env) : Judges (Γ.bind d) h (.univ 0) :=
  ofOld (g:=[d]) (TT.checked 140 rfl) (Extends.empty.bind _)

theorem selectTyped (Γ : Env) : Judges (stage Γ) t goal := by
  have ex : Extends (stage Γ) [h,d] := Extends.bind (Extends.empty.bind _) _
  have r : Judges (stage Γ) t z := ofOld (TT.checked 140 rfl) ex
  have q : Judges (stage Γ) goal (.univ 0) := ofOld (TT.checked 140 rfl) ex
  exact r.conv q (.bind (.refl _) (.bind (.refl _) (.bind .beta .beta)))

theorem argBeta : Conv arg X := .trans .beta (.two (.two (.refl _) .beta) (.refl _))
theorem valBeta : Conv val X := .trans .beta (.two (.two (.refl _) .beta) (.refl _))

theorem unitTyped (Γ : Env) : Judges (stage Γ) u (.univ 0) := by
  let Δ := (stage Γ).bind (I 0)
  have e : Extends Δ [I 0,h,d] := Extends.bind (Extends.bind (Extends.empty.bind _) _) _
  have qa : Judges Δ a (.univ 0) := ofOld (TT.checked 140 rfl) e
  have e' : Extends (Δ.bind a) [a,I 0,h,d] := Extends.bind e a
  have qarg : Judges (Δ.bind a) arg (.univ 0) := ofOld (TT.checked 140 rfl) e'
  have qX : Judges (Δ.bind a) X (.univ 0) := ofOld (TT.checked 140 rfl) e'
  have qx : Judges (Δ.bind a) (.var 0) X := Judges.here
  have qf : Judges (Δ.bind a) functorCode (arg.fn val) := ofOld (TT.checked 140 rfl) e'
  have qc := (qf.applyFn (qx.conv qarg argBeta.symm)).conv qX valBeta
  exact .pi (.basic .interval) (.pi qa (.ident qX qc qx))

end Input
end RSTT.FlatParameters.Derivation.Promotion
