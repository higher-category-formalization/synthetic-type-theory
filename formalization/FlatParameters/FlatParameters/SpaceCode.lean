import FlatParameters.CovTest

/-! Conversion to the original closed space code. The equivalence
and the predicate below use the actual lift condition in TT.spaces. -/
namespace RSTT.FlatParameters.Space
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

theorem spaceEq : TT.spaces 0 = Expr.bind .sigma universe₀ (transpose universe₀ raw) := rfl
theorem pointsEq : TT.points 0 = Expr.bind .lam (TT.spaces 0) (.one .fst (.var 0)) := rfl

theorem transposeCongr (a t : Expr) {p q : Expr} (e : Conv p q) :
    Conv (transposeAt a p t) (transposeAt a q t) := by
  have s : Conv (.bind .sigma a.power p) (.bind .sigma a.power q) :=
    .bind (.refl _) e
  have m := convFeed s (Conv.bind (o := .lam) s (.refl (.one .fst (.var 0))))
    (relative (shift2 a) (.var 1) (.var 0) (shift2 t))
  simp only [relative,sub_fiber,maps_sub,sub,unit_sub,Expr.power,sub_fn,feed1,feed0,feed2] at m
  exact m

theorem atRaw : Conv (transpose universe₀ (Display.eval test)) (transpose universe₀ raw) :=
  transposeCongr _ _ ((Ext.familyBeta edges raw).ren (up Nat.succ))

theorem bodyConversion : Conv (Display.eval amazing) (transpose universe₀ raw) :=
  (Ext.familyBeta universe₀ (transpose universe₀ (Display.eval test))).trans atRaw

theorem codeConversion : Conv (Display.total universe₀ amazing) (TT.spaces 0) :=
  .bind (.refl _) bodyConversion

theorem universeTyped (Γ : Env) : Judges Γ (TT.spaces 0) (.univ 1) := closed TT.spaces_typed Γ
theorem decodeTyped (Γ : Env) : Judges Γ (TT.points 0) ((TT.spaces 0).fn universe₀) :=
  closed TT.points_typed Γ

theorem bodyTyped (Γ : Env) :
    Judges (Γ.bind universe₀) (transpose universe₀ raw) (.univ 1) :=
  transposeTyped (.typeU 0) (rawTyped _)

theorem subtype (Γ : Env) :
    Judges Γ unique (.bind .pi universe₀ (Test.prop (transpose universe₀ raw))) :=
  (amazingProp Γ).conv (.pi (.typeU 0) (Test.propTyped (bodyTyped Γ)))
    (.bind (.refl _) (Test.propCongr bodyConversion))

end RSTT.FlatParameters.Space
