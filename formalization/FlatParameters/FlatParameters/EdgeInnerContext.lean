import FlatParameters.EdgeInnerEvaluation

/-! The marked family in the open context of a dependent triangle and a section. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition.Inner
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (orth rows slice)
open MarkDistribution (mark)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000


open ShortEdges (actual)
open GluingHorn (rim predProp restr orthogonal flatAt)
def T := TT.simplex
def R := Side.predicate actual
def Q := lam T fun z => eq (fst (snd z)) lo
def H := union T R Q
def D := free 0
def s := free 1
def context (Γ : Env) := (Γ.bind (arr T (U 0) 0)).bind (rows T D 1)
def M := fixed T Q D s
def X := flatAt T M
def Y := Side.marked actual M
def Z := Side.rows actual M
def L := restr T R M
def U' := Side.evalSide actual M
def fromFace := orthogonal T H D
def faceResult := orthogonal T R M
def evaluation := isEquiv Y Z U'
def goal := isEquiv X Z (compose X U' L)
def rightTest := orth I T TT.edge12 (lam T fun z =>
  mark (eq (fst (snd z)) lo) (app D z) (app s z))
def premise := orth TT.horn T TT.incl D

def setR := lam T fun u => two (constant .intervalSet) (fst u) hi
def setQ := lam T fun u => two (constant .intervalSet) (fst (snd u)) lo
def literal := lam T fun u => mark (eq (fst (snd u)) lo) (app D u) (app s u)
def testSource := rows T literal
def testTarget := rows I (slice I TT.edge12 literal)
def testTarget' := all I fun i => app literal (app TT.edge12 i)
def testArrow := lam testSource (slice I TT.edge12)
def hornSource := rows T D
def hornTarget := rows TT.horn (slice TT.horn TT.incl D)
def hornTarget' := all TT.horn fun i => app D (app TT.incl i)
def hornArrow := lam hornSource (slice TT.horn TT.incl)
def setR' := all T fun u => mere (eq (fst u) hi)
def setQ' := all T fun u => mere (eq (fst (snd u)) lo)
def including := Side.inclusion actual (free 3)
def top := Side.side actual (free 3)
def F := Side.face actual
def val := app M top
def vertex := app R top
def atLine (Γ : Env) := ((context Γ).bind (Y 2)).bind (I 3)
theorem mTyped (Γ : Env) : Judges (context Γ) (M 2) (arr T (U 0) 2) :=
  ofOld (g:=[rows T D 1,arr T (U 0) 0]) (TT.checked 115 (by decide +kernel))
    (Extends.bind (Extends.empty.bind _) _)
theorem xTyped (Γ : Env) : Judges (context Γ) (X 2) (U 0 2) :=
  ofOld (g:=[rows T D 1,arr T (U 0) 0]) (TT.checked 115 (by decide +kernel))
    (Extends.bind (Extends.empty.bind _) _)
theorem yTyped (Γ : Env) : Judges (context Γ) (Y 2) (U 0 2) :=
  ofOld (g:=[rows T D 1,arr T (U 0) 0]) (TT.checked 115 (by decide +kernel))
    (Extends.bind (Extends.empty.bind _) _)
theorem zTyped (Γ : Env) : Judges (context Γ) (Z 2) (U 0 2) :=
  ofOld (g:=[rows T D 1,arr T (U 0) 0]) (TT.checked 115 (by decide +kernel))
    (Extends.bind (Extends.empty.bind _) _)
theorem lTyped (Γ : Env) : Judges (context Γ) (L 2) (arr X Y 2) :=
  ofOld (g:=[rows T D 1,arr T (U 0) 0]) (TT.checked 115 (by decide +kernel))
    (Extends.bind (Extends.empty.bind _) _)
theorem rimTyped (Γ : Env) : Judges (context Γ) (fromFace 2) (U 0 2) :=
  ofOld (g:=[rows T D 1,arr T (U 0) 0]) (TT.checked 115 (by decide +kernel))
    (Extends.bind (Extends.empty.bind _) _)
theorem rTyped (Γ : Env) : Judges (context Γ) (R 2) (arr T (U 0) 2) :=
  ofOld (g:=[rows T D 1,arr T (U 0) 0]) (TT.checked 115 (by decide +kernel))
    (Extends.bind (Extends.empty.bind _) _)
theorem qTyped (Γ : Env) : Judges (context Γ) (Q 2) (arr T (U 0) 2) :=
  ofOld (g:=[rows T D 1,arr T (U 0) 0]) (TT.checked 115 (by decide +kernel))
    (Extends.bind (Extends.empty.bind _) _)
theorem tsxTyped (Γ : Env) : Judges (context Γ) (testSource 2) (U 0 2) :=
  ofOld (g:=[rows T D 1,arr T (U 0) 0]) (TT.checked 115 (by decide +kernel))
    (Extends.bind (Extends.empty.bind _) _)
theorem ttxTyped (Γ : Env) : Judges (context Γ) (testTarget 2) (U 0 2) :=
  ofOld (g:=[rows T D 1,arr T (U 0) 0]) (TT.checked 115 (by decide +kernel))
    (Extends.bind (Extends.empty.bind _) _)
theorem taxTyped (Γ : Env) : Judges (context Γ) (testArrow 2) (arr testSource testTarget' 2) :=
  ofOld (g:=[rows T D 1,arr T (U 0) 0]) (TT.checked 115 (by decide +kernel))
    (Extends.bind (Extends.empty.bind _) _)
theorem hsxTyped (Γ : Env) : Judges (context Γ) (hornSource 2) (U 0 2) :=
  ofOld (g:=[rows T D 1,arr T (U 0) 0]) (TT.checked 115 (by decide +kernel))
    (Extends.bind (Extends.empty.bind _) _)
theorem htxTyped (Γ : Env) : Judges (context Γ) (hornTarget 2) (U 0 2) :=
  ofOld (g:=[rows T D 1,arr T (U 0) 0]) (TT.checked 115 (by decide +kernel))
    (Extends.bind (Extends.empty.bind _) _)
theorem haxTyped (Γ : Env) : Judges (context Γ) (hornArrow 2) (arr hornSource hornTarget' 2) :=
  ofOld (g:=[rows T D 1,arr T (U 0) 0]) (TT.checked 115 (by decide +kernel))
    (Extends.bind (Extends.empty.bind _) _)
theorem rSortTyped (Γ : Env) : Judges (context Γ) (GluingHorn.predProp T R 2) (U 0 2) :=
  ofOld (g:=[rows T D 1,arr T (U 0) 0]) (TT.checked 115 (by decide +kernel))
    (Extends.bind (Extends.empty.bind _) _)
theorem qSortTyped (Γ : Env) : Judges (context Γ) (GluingHorn.predProp T Q 2) (U 0 2) :=
  ofOld (g:=[rows T D 1,arr T (U 0) 0]) (TT.checked 115 (by decide +kernel))
    (Extends.bind (Extends.empty.bind _) _)
theorem rRawTyped (Γ : Env) : Judges (context Γ) (setR 2) (setR' 2) :=
  ofOld (g:=[rows T D 1,arr T (U 0) 0]) (TT.checked 115 (by decide +kernel))
    (Extends.bind (Extends.empty.bind _) _)
theorem qRawTyped (Γ : Env) : Judges (context Γ) (setQ 2) (setQ' 2) :=
  ofOld (g:=[rows T D 1,arr T (U 0) 0]) (TT.checked 115 (by decide +kernel))
    (Extends.bind (Extends.empty.bind _) _)
theorem topTyped (Γ : Env) : Judges (atLine Γ) (top 4) (T 4) :=
  ofOld (g:=[I 3,Y 2,rows T D 1,arr T (U 0) 0]) (TT.checked 115 (by decide +kernel))
    (Extends.bind (Extends.bind (Extends.bind (Extends.empty.bind _) _) _) _)
theorem faceTyped (Γ : Env) : Judges (atLine Γ) (F 4) (U 0 4) :=
  ofOld (g:=[I 3,Y 2,rows T D 1,arr T (U 0) 0]) (TT.checked 115 (by decide +kernel))
    (Extends.bind (Extends.bind (Extends.bind (Extends.empty.bind _) _) _) _)
theorem valTyped (Γ : Env) : Judges (atLine Γ) (val 4) (U 0 4) :=
  ofOld (g:=[I 3,Y 2,rows T D 1,arr T (U 0) 0]) (TT.checked 115 (by decide +kernel))
    (Extends.bind (Extends.bind (Extends.bind (Extends.empty.bind _) _) _) _)
theorem vertexTyped (Γ : Env) : Judges (atLine Γ) (vertex 4) (U 0 4) :=
  ofOld (g:=[I 3,Y 2,rows T D 1,arr T (U 0) 0]) (TT.checked 115 (by decide +kernel))
    (Extends.bind (Extends.bind (Extends.bind (Extends.empty.bind _) _) _) _)

end RSTT.FlatParameters.Derivation.EdgeComposition.Inner
