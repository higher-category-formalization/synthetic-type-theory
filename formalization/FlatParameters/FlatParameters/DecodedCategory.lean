import FlatParameters.FourConditions

/-! Test the family on the code itself. The identity name avoids any
assumption of simpliciality of the base. -/
namespace RSTT.FlatParameters.Categories
open TT Products Transpose LICS.Mode
variable {Γ : Env} {x h : Expr}
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

def own := Expr.pack (names TT.cat TT.objects) (Canonical.idFn TT.cat) (.one .eta TT.objects)

theorem ownTyped (Γ : Env) : Judges Γ own (names TT.cat TT.objects) := by
  have a := categoryTyped Γ
  have f := objectsTyped Γ
  have e := Canonical.idTyped a
  have p := (a.post a f).applyFn e
  have t := (Judges.piEta f).conv (Judges.ident (a.fn (.typeU 0)) p f)
    (.two (Space.etaComposition _ _).symm (.refl _))
  refine .pack (namesTyped a f) e ?_
  rw [Expr.subst,Expr.subst,Expr.sub_wk,Expr.sub_wk]
  exact t

def decodeConditions :=
  Expr.one .out (.two .app (.one .fst (classify TT.cat TT.objects)) (.one .introFlat own))

theorem decoder (Γ : Env) : Judges Γ decodeConditions (four TT.cat TT.objects) := by
  have w := classifyTyped (categoryTyped (Γ.lock flat)) (objectsTyped _)
  exact .out ((Judges.fst w).applyFn (.introFlat (ownTyped _)))

theorem tailTyped {a b t : Expr} (ht : Judges Γ t (pairOf a b)) :
    Judges Γ (.one .snd t) b := by
  have q := Judges.snd ht
  rw [Expr.sub_wk] at q
  exact q

theorem decoderSimp (Γ : Env) : Judges Γ (.one .fst decodeConditions)
    (Display.sections TT.cat simplicial TT.objects) := .fst (decoder Γ)

theorem decoderRezk (Γ : Env) : Judges Γ (.one .fst (.one .snd decodeConditions))
    (Display.sections TT.cat rezk TT.objects) := .fst (tailTyped (decoder Γ))

theorem decoderInner (Γ : Env) :
    Judges Γ (.one .fst (.one .snd (.one .snd decodeConditions)))
      (Display.sections TT.cat.power.power square (powMap TT.cat.power (powMap TT.cat TT.objects))) :=
  .fst (tailTyped (tailTyped (decoder Γ)))

theorem decoderCoherent (Γ : Env) :
    Judges Γ (.one .snd (.one .snd (.one .snd decodeConditions)))
      (Display.sections TT.cat.power lifts (powMap TT.cat TT.objects)) :=
  tailTyped (tailTyped (tailTyped (decoder Γ)))

end RSTT.FlatParameters.Categories
