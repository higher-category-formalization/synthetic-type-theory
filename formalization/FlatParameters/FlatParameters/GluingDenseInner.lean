import FlatParameters.GluingDenseSquare
import FlatParameters.GluingInner

/-! The original dependent horn test and the gluing family over
(C → Cat) × I, under a locality test for the inequalities. -/

namespace RSTT.FlatParameters
open TT Derivation.GluingHorn
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

namespace Derivation.GluingHorn.LocalCut
open TT.Form Disjunction Horn

def localUnary := endpoints I hi meet

def unaryToSquare := evaluate (evaluate (evaluate (.two .app (toSquare 0) (move 0))
    (I 0) (hi 0)) (meet 0) (join 0)) joined capped

theorem unaryToSquareTyped (Γ : Env) :
    Judges Γ unaryToSquare (arr localUnary (square I hi meet) 0) := by
  have v : Judges Γ (.two .app (toSquare 0) (move 0)) (squareRule 0) :=
    (LocalCut.squareChecked.app LocalCut.moveChecked).closed 0 Γ
  have s := (((v.app (.basic .interval)).app (.basic .hi)).app (.basic .meet)).app (.basic .join)
  have h := (s.app (joinedTyped Γ)).app (cappedTyped Γ)
  exact h

def specialize := Expr.two .app (evaluate (evaluate (evaluate cutBySquare (I 0) (lo 0)) (hi 0)
  (meet 0)) (.basic .intervalSet) (.basic .botLe)) (.basic .meetComm)

theorem specializeTyped (Γ : Env) : Judges Γ specialize (arr (square I hi meet) rawRule 0) := by
  have v := cutBySquareTyped Γ
  have r := (((v.app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app (.basic .meet)
  have h := ((r.app (.basic .intervalSet)).app (.basic .botLe)).app (.basic .meetComm)
  exact h

variable {Γ : Env} {v : Expr}

def inner (v : Expr) := Expr.two .app specialize (.two .app unaryToSquare v)
theorem innerTyped (hv : Judges Γ v (localUnary 0)) :
    Judges Γ (inner v) (innerCut 0) := by
  have h := (LocalCut.specializeTyped Γ).app ((unaryToSquareTyped Γ).app hv)
  exact h.conv (innerCutTyped Γ) rawBeta

def assembled (v : Expr) := evaluate atShape byHorn (inner v)

theorem assembledTyped (hv : Judges Γ v (localUnary 0)) :
    Judges Γ (assembled v) (actualTest 0) := by
  have x := (byHornTyped Γ).conv (actualRowsTyped Γ) rowsBeta
  have y := (innerTyped hv).conv (actualCutTyped Γ) cutBeta
  exact ((atShapeTyped Γ).app x).app y

def atCodes (v : Expr) := Expr.two .app useDecode (assembled v)
theorem atCodesTyped (hv : Judges Γ v (localUnary 0)) :
    Judges Γ (atCodes v) (onCodes 0) := (useDecodeTyped Γ).app (assembledTyped hv)

end Derivation.GluingHorn.LocalCut

namespace Directed
open Categories

variable {Γ : Env} {v c p : Expr}

def localCodes (v : Expr) := evaluate (evaluate (LocalCut.atCodes v) TT.cat TT.objects)
  (.one .fst decodeConditions) Triangle.universal

theorem localCodesTyped (hv : Judges Γ v (LocalCut.localUnary 0)) :
    Judges Γ (localCodes v) (overBases TT.cat TT.objects) := by
  have h : Judges Γ (LocalCut.atCodes v) (.bind .pi (.univ 1) (withCode (.var 0))) :=
    LocalCut.atCodesTyped hv
  have k := h.app (categoryTyped Γ)
  rw [← sub_replace,sub_withCode,sub_replace] at k
  have m := k.app (objectsTyped Γ)
  rw [← sub_replace,sub_decoding,sub_replace,sub_replace,Expr.sub_wk] at m
  exact (m.applyFn (decoderSimp Γ)).applyFn (Triangle.universalTyped Γ)

def localAtBase (v c : Expr) := Expr.two .app (localCodes v) c

theorem localAtBaseTyped (hv : Judges Γ v (LocalCut.localUnary 0)) (hc : Judges Γ c U) :
    Judges Γ (localAtBase v c)
      ((Expr.two .app Realization.segalCode c).fn (squaresAt TT.cat TT.objects c)) := by
  have h := (localCodesTyped hv).app hc
  rw [← sub_replace,sub_fn,sub_squaresAt,sub_replace,sub_replace,Expr.sub_wk,sub_replace,
    Expr.sub_wk,sub_replace,Expr.subst,Expr.subst] at h
  rw [← sub_replace,constSub _ (Realization.codeTyped .empty)] at h
  exact h

def localInnerProof (p v : Expr) :=
  Expr.two .app (localAtBase v (.one .fst p)) (pointSegal p)

theorem localPointInner (hp : Judges Γ p TT.cat) (hv : Judges Γ v (LocalCut.localUnary 0)) :
    Judges Γ (localInnerProof p v)
      (Categories.inner (product (.one .fst p)) (familyOn (.one .fst p))) := by
  have k := (localAtBaseTyped hv (.fst hp)).applyFn (pointSegalTyped hp)
  have t := innerTyped (productTyped (.fst hp)) (familyOnTyped (.fst hp))
  exact k.conv t ((fromSquaresBeta _).trans (Triangle.inputComparison _ _).symm)

end Directed
end RSTT.FlatParameters
