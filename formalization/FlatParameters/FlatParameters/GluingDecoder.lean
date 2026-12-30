import FlatParameters.GluingCodes
import FlatParameters.LiftedSlice

/-! Substitution in the code parameter and its decoder. -/

namespace RSTT.FlatParameters.Directed
open TT Categories Derivation.GluingHorn
set_option maxRecDepth 24000
set_option maxHeartbeats 3500000

def pairs (x c : Expr) := Expr.bind .sigma (c.fn x) I
def overDiagram (o c d : Expr) := Expr.bind .lam c
  (.two .app (o.wk 0) (Display.eval d))
def byDiagram (x o c : Expr) :=
  Expr.bind .lam (pairs x c) (combined (c.wk 0)
    (overDiagram (o.wk 0) (c.wk 0) (.one .fst (.var 0))) (condition (.one .snd (.var 0))))
def squaresAt (x o c : Expr) := Triangle.fromSquares (pairs x c) (byDiagram x o c) Triangle.hornTest
def overBases (x o : Expr) := Expr.bind .pi U ((Expr.two .app Realization.segalCode (.var 0)).fn
    (squaresAt (x.wk 0) (o.wk 0) (.var 0)))
def decoding (x o : Expr) := (Display.sections x simplicial o).fn
    ((Triangle.inner x o).fn (overBases x o))
def withCode (x : Expr) := Expr.bind .pi (x.fn U) (decoding (x.wk 0) (.var 0))

theorem sub_pairs (s : Sub) (x c : Expr) :
    sub s (pairs x c) = pairs (sub s x) (sub s c) := by
  simp only [pairs,sub,sub_fn]

theorem sub_overDiagram (s : Sub) (o c d : Expr) :
    sub s (overDiagram o c d) = overDiagram (sub s o) (sub s c) (sub s d) := by
  simp only [overDiagram,Display.eval,sub,sub_wk]; rfl

theorem sub_byDiagram (s : Sub) (x o c : Expr) :
    sub s (byDiagram x o c) = byDiagram (sub s x) (sub s o) (sub s c) := by
  simp only [byDiagram,sub,sub_pairs,sub_combined,condition,sub_overDiagram,sub_wk]; rfl

theorem sub_squaresAt (s : Sub) (x o c : Expr) :
    sub s (squaresAt x o c) = squaresAt (sub s x) (sub s o) (sub s c) := by
  simp only [squaresAt,Triangle.sub_fromSquares,sub_pairs,sub_byDiagram,
    constSub s (Triangle.hornTestTyped .empty)]

theorem sub_overBases (s : Sub) (x o : Expr) :
    sub s (overBases x o) = overBases (sub s x) (sub s o) := by
  simp only [overBases,sub,sub_fn,sub_squaresAt,sub_wk,U,constSub _ (Realization.codeTyped .empty)]
  rfl

theorem sub_decoding (s : Sub) (x o : Expr) :
    sub s (decoding x o) = decoding (sub s x) (sub s o) := by
  simp only [decoding,sub_fn,Display.sub_sections,sub_overBases,Triangle.inner,
    Triangle.sub_allTriangles,constSub s (Triangle.hornTestTyped .empty),
    constSub s (simplicialTyped .empty)]

theorem sub_withCode (s : Sub) (x : Expr) :
    sub s (withCode x) = withCode (sub s x) := by
  simp only [withCode,sub,sub_fn,U,sub_decoding,sub_wk]; rfl

variable {Γ : Env} {v : Expr}

def fromCodes (v : Expr) := evaluate (evaluate (atCodes v) TT.cat TT.objects)
  (.one .fst decodeConditions) Triangle.universal

theorem fromCodesTyped (hv : Judges Γ v (unary 0)) :
    Judges Γ (fromCodes v) (overBases TT.cat TT.objects) := by
  have h : Judges Γ (atCodes v) (.bind .pi (.univ 1) (withCode (.var 0))) := atCodesTyped hv
  have k := h.app (categoryTyped Γ)
  rw [← sub_replace,sub_withCode,sub_replace] at k
  have m := k.app (objectsTyped Γ)
  rw [← sub_replace,sub_decoding,sub_replace,sub_replace,Expr.sub_wk] at m
  exact (m.applyFn (decoderSimp Γ)).applyFn (Triangle.universalTyped Γ)

end RSTT.FlatParameters.Directed
