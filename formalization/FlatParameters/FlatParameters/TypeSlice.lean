import FlatParameters.GluingEndpoints

/-! Transpose the line and keep its specified terminal path. This
slice is formed in the universe of small types. -/

namespace RSTT.FlatParameters.Directed
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

def line (c d : Expr) :=
  Expr.bind .lam I (family (c.wk 0) (d.wk 0) (.var 0))

def slice (c : Expr) :=
  Expr.bind .sigma (I.fn (.univ 0)) (.two .ident (.two .app (.var 0) hi) (c.wk 0))

def inSlice (c d : Expr) := Expr.pack (slice c) (line c d) (phi c d)
def program := TT.program TT.cat (inSlice (.var 1) (.var 0))

theorem sub_line (s : Sub) (c d : Expr) :
    sub s (line c d) = line (sub s c) (sub s d) := by
  simp only [line,sub,sub_family,sub_wk]; rfl

theorem sub_slice (s : Sub) (c : Expr) : sub s (slice c) = slice (sub s c) := by
  simp only [slice,sub,sub_wk]; rfl

theorem sub_inSlice (s : Sub) (c d : Expr) :
    sub s (inSlice c d) = inSlice (sub s c) (sub s d) := by
  rw [inSlice,sub,sub_slice,sub_line,sub_phi]; rfl

theorem lineBeta (c d i : Expr) : Conv (.two .app (line c d) i) (family c d i) := by
  refine Conv.trans .beta ?_
  rw [← sub_replace,sub_family]
  simp only [sub_replace,Expr.sub_wk]
  exact .refl _

theorem evaluates (c d i : Expr) :
    Conv (.two .app (.one .fst (inSlice c d)) i) (family c d i) :=
  .trans (.two .fst (.refl _)) (lineBeta c d i)

theorem computes (c d : Expr) : Conv (.one .snd (inSlice c d)) (phi c d) := .snd

variable {Γ : Env} {c d : Expr}
variable (hc : Judges Γ c (.univ 0)) (hd : Judges Γ d (c.fn TT.cat))

include hc hd in
theorem lineTyped : Judges Γ (line c d) (I.fn (.univ 0)) := by
  have v := hd.wkFn I
  rw [Expr.constant_wk TT.cat_typed.scope] at v
  exact .lam (.basic .interval) (familyTyped (hc.wk I) v .here)

include hc in
theorem sliceTyped : Judges Γ (slice c) (.univ 1) := by
  let u := I.fn (.univ 0)
  have v : Judges (Γ.bind u) (.var 0) u := .here
  exact .sigma (i:=1) (j:=1) (Judges.fn (i:=0) (j:=1) (.basic .interval) (.typeU 0))
    (.ident (.typeU 0) (v.applyFn (.basic .hi)) (hc.wk u))

include hc hd in
theorem inSliceTyped : Judges Γ (inSlice c d) (slice c) := by
  have t := lineTyped hc hd
  refine .pack (sliceTyped hc) t ?_
  simp only [Expr.subst,Expr.sub_wk]
  exact (phiTyped hc hd).conv (.ident (.typeU 0) (t.applyFn (.basic .hi)) hc)
    (.two (lineBeta c d hi).symm (.refl _))

theorem programTyped (Γ : Env) :
    Judges Γ program (TT.signature TT.cat (slice (.var 1))) := by
  have t : Judges (Γ.bind (.univ 0)) (TT.diagram TT.cat) (.univ 1) :=
    .pi (i:=0) (j:=1) .here (Categories.categoryTyped _)
  have d : Judges ((Γ.bind (.univ 0)).bind (TT.diagram TT.cat)) (.var 0)
      ((Expr.var 1).fn TT.cat) := by
    have w := Judges.here (Γ:=Γ.bind (.univ 0)) (a:=TT.diagram TT.cat)
    simp only [TT.diagram,Expr.wk,Expr.fn,Expr.constant_wk TT.cat_typed.scope] at w ⊢
    exact w
  exact .lam (.typeU 0) (.lam t (inSliceTyped (Judges.here.wk _) d))

end RSTT.FlatParameters.Directed
