import FlatParameters.EdgeTransfer
import FlatParameters.EdgeRepresent
import FlatParameters.EdgeRule

/-! The fixed outer horn condition supplies the marked diagonal test, including the path at the common endpoint. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition
open TT TT.Form TT.Induction Disjunction
open MarkDistribution (mark)
open RelativeGluing (arrow rows slice orth atMaps ortho)
set_option maxRecDepth 28000
set_option maxHeartbeats 1500000
set_option pp.maxSteps 1200

namespace Outer
open ShortEdges (Frame applyFrame)
open Promotion

def localTest := invertible Y Z j
def readOp := Matching.together Y H Z W v w j q representOp originOp secondOp
theorem readTyped (Γ : Env) : Judges (env Γ) readOp (Matching.result localTest middle) := by
  have z := ((((Matching.squareTyped (env Γ)).app (ySort Γ)).app (hSort Γ)).app
    (zSort Γ)).app (wSort Γ)
  have l := (((z.app (vTyped Γ)).app (wTyped Γ)).app (jTyped Γ)).app (qTyped Γ)
  exact ((l.app (representTyped Γ)).app (originTyped Γ)).app (secondTyped Γ)
def diagonalOp := Matching.opp boundary transferOp (.one .snd readOp)
theorem diagonalTyped (Γ : Env) : Judges (env Γ) diagonalOp (boundary.fn localTest) :=
  Matching.oppTyped (b:=middle) (Cocart.inputTyped Γ) (transferTyped Γ)
    (Matching.reverse (readTyped Γ))
def triangle := onShape ShortEdges.actual A
def traceOf := onShape ShortEdges.actual X
def conversionGoal := diagonalAt triangle traceOf 2
def assign : Sub := Transpose.add (Transpose.add (fun _ => .univ 0) (triangle 2)) (traceOf 2)
theorem triangleTyped (Γ : Env) : Judges (env Γ) (triangle 2) (arrow TT.simplex 2) := by
  have t := Judges.here (Γ:=env Γ) (a:=Triangle.shape)
  exact .lam (Triangle.shapeTyped _) ((((aVar Γ).wk Triangle.shape).app t.fst).app t.snd.fst)
theorem sectionTyped (Γ : Env) : Judges (env Γ) (traceOf 2) (rows TT.simplex triangle 2) := by
  have t := Judges.here (Γ:=env Γ) (a:=Triangle.shape)
  have v := (((xVar Γ).wk Triangle.shape).app t.fst).app t.snd.fst
  have a : Judges ((env Γ).bind Triangle.shape) (app triangle (free 2) 3) (.univ 0) :=
    ((triangleTyped Γ).wk Triangle.shape).app t
  exact .lam (Triangle.shapeTyped _) (v.conv a (.symm .beta))
theorem assigned (Γ : Env) : SubOK (Inner.context .empty) (env Γ) assign := by
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact sectionTyped Γ)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact triangleTyped Γ)
  intro k a ρ z
  cases z.1
theorem conversionSort (Γ : Env) : Judges (env Γ) conversionGoal (.univ 0) :=
  (cornerSort .empty).replace (assigned Γ)

def markAt := lam TT.simplex fun z =>
  mark (eq (fst (snd z)) lo) (app triangle z) (app traceOf z)
def full := rows TT.simplex markAt
def line := rows I (slice I TT.diagonal markAt)
def alongLine := lam full (slice I TT.diagonal)
theorem fullBeta : Conv Y (full 2) :=
  ((conversion _ _ 50).get (by decide +kernel)).down

def vertex (i : Form) := Horn.atPoint I Promotion.meet i i (app same i)
def unpacked := all I fun i =>
  let z := vertex i
  mark (eq (fst (snd z)) lo) (app triangle z) (app traceOf z)
def normalized := all I fun i => mark (eq i lo) (two A i i) (two X i i)
theorem triangleAt :
    Conv (app triangle (vertex (free 2)) 3) (two A (free 2) (free 2) 3) :=
  .trans .beta (.two (.two (.refl _) .fst) (.trans (.one .snd) .fst))
theorem sectionAt :
    Conv (app traceOf (vertex (free 2)) 3) (two X (free 2) (free 2) 3) :=
  .trans .beta (.two (.two (.refl _) .fst) (.trans (.one .snd) .fst))
theorem unpack : Conv (line 2) (unpacked 2) :=
  .bind (.refl _) (.trans .beta (.trans (.two (.refl _) .beta) .beta))
theorem unpackBeta : Conv (unpacked 2) (normalized 2) :=
  .bind (.refl _) (.bind triangleAt
    (.bind (.two (.trans (.one .snd) .fst) (.refl _))
      (.two (.refl _) (convWk (convWk sectionAt)))))
theorem lineBeta : Conv Z (line 2) := by
  have e : Conv Z (normalized 2) :=
    .bind (.refl _) (.bind .beta (.bind (.refl _) (.two (.refl _) .beta)))
  exact e.trans (unpack.trans unpackBeta).symm
theorem arrowBeta : Conv j (alongLine 2) :=
  .bind fullBeta (.refl _)
theorem conversionBeta : Conv localTest conversionGoal :=
  GluingHorn.mapCongr fullBeta lineBeta arrowBeta
theorem markedTyped (Γ : Env) : Judges (env Γ) diagonalOp (boundary.fn conversionGoal) :=
  (diagonalTyped Γ).conv ((Cocart.inputTyped Γ).fn (conversionSort Γ))
    (.bind (.refl _) (convWk conversionBeta))

end Outer

end RSTT.FlatParameters.Derivation.EdgeComposition
