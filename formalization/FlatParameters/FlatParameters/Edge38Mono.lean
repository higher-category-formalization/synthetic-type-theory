import FlatParameters.Edge38Over
import FlatParameters.ArrowReturn

/-! One parameter type suffices. Apply the boxed comparison at the
universal pair of lifts, then evaluate their equality in each fiber. -/
namespace RSTT.FlatParameters.Derivation.Edge38
open TT Diagram38
set_option maxRecDepth 30000
set_option maxHeartbeats 4500000

variable {Γ : Env} {x y a b f p e c t : Expr}
theorem boxedMap (ha : Judges (Γ.lock .flat) a (.univ 1)) (hb : Judges (Γ.lock .flat) b (.univ 1))
    (hf : Judges (Γ.lock .flat) f (a.fn b)) (hp : Judges (Γ.lock .flat) p (invertible a b f)) :
    ∃ v, Judges Γ v (Detection.flatTest a b f) := by
  have h := FlatEquiv.mapTyped ha hb (packEquiv ha hb hf hp)
  have u := equivProof h
  let k := Expr.one .fst (FlatEquiv.map 1 1 a b (.pack (equivType a b) f p))
  have m : Conv k (.one .mapFlat f) := .trans .fst (.one .fst)
  have q := convSub (s:=args (.one .flat a) (.one .flat b) k)
    (t:=args (.one .flat a) (.one .flat b) (.one .mapFlat f))
    (by intro n; cases n with
        | zero => exact m
        | succ n => exact .refl _) (invertible (.var 2) (.var 1) (.var 0))
  rw [sub_invertible,sub_invertible] at q
  exact ⟨_,u.conv (invertibleTyped (.flat ha) (.flat hb) (.mapFlat hf)) q⟩

theorem classified (hx : Judges (Γ.lock .flat) x (.univ 1))
    (ht : Judges Γ t (Reverse.conclusion x)) (hy : Judges (Γ.lock .flat) y (x.fn arrowType)) :
    ∃ v, Judges Γ v (Test.prop (.one .flat (fiber (x.fn TT.cat.power) (overall x) y))) := by
  have a := hx.fn (edgesTyped _)
  have b := inputTyped hx
  have c := Diagram38.targetTyped hx
  have d := hx.fn (arrowTypeTyped _)
  have i := overallTyped hx
  have j := rowsTyped hx
  have k := forgetTyped hx
  obtain ⟨_,q⟩ := unique hx hy
  obtain ⟨_,l⟩ := firstTriangle hx
  have h := Fibers.boxed b c d j k (Diagram38.mapTyped hx) l ht hy
  have r := Test.pullTyped (.flat (fiberTyped b d j hy)) (.flat (fiberTyped c d k hy)) h
     (Test.flatProp (fiberTyped c d k hy) q)
  obtain ⟨_,s⟩ := invertibleUncurry hx
  obtain ⟨_,z⟩ := boxedMap a b (uncurryTyped hx) s
  obtain ⟨_,w⟩ := secondTriangle hx
  have o := Fibers.boxed a b d i j (uncurryTyped hx) w z hy
  exact ⟨_,Test.pullTyped (.flat (fiberTyped a d i hy)) (.flat (fiberTyped b d j hy)) o r⟩

theorem embedding (hc : Judges (Γ.lock .flat) c (GluingHorn.LocalCut.localUnary 0))
    (a4 : Judges (Γ.lock .flat) e (Glue36.A4.four 0)) (a5 : TotalContraction.Detects 1)
    (a6 : Detection.SeparatesAt 1 (fun Δ z => ∃ k, Judges Δ k z)) :
    ∃ p, Judges Γ p (Detection.embedding TT.cat.power arrowType Edge38.read) := by
  have a := edgesTyped (Γ.lock .flat)
  have b := arrowTypeTyped (Γ.lock .flat)
  have f := readTyped (Γ.lock .flat)
  have h := testTyped a b f
  obtain ⟨_,d⟩ := ArrowIdentity.cylinder hc a4 a5 a6 h
  obtain ⟨_,u⟩ := classified h d (baseTyped a b f)
  exact detect a b f u

end RSTT.FlatParameters.Derivation.Edge38
