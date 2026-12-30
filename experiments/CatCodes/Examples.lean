import FlatParameters.FlatCategories
open RSTT RSTT.TT RSTT.FlatParameters RSTT.FlatParameters.Categories
open RSTT.FlatParameters.Products
set_option maxRecDepth 24000

variable {Γ : Env} {x h : Expr}

example : Conv (Display.total (.univ 0) fields) TT.cat := codeConversion
example : Conv (Display.fst (.univ 0) fields) TT.objects := projectConversion
example : TT.catTest = raw := rawEq

example (hx : Judges (Γ.lock .flat) x (.univ 1))
    (hh : Judges (Γ.lock .flat) h (x.fn (.univ 0))) :
    Judges Γ (classify x h) (equivType
      (.one .flat (fiber (x.fn TT.cat) (post x TT.cat TT.objects) h))
      (.one .flat (pairOf (Display.sections x Categories.simplicial h)
        (pairOf (Display.sections x Categories.rezk h)
          (pairOf (Display.sections x.power.power Categories.square
            (powMap x.power (powMap x h))) (Display.sections x.power lifts (powMap x h))))))) :=
  classifyTyped hx hh

example : Judges Γ decodeConditions (four TT.cat TT.objects) := decoder Γ

example : Judges Γ (.one .fst (.one .snd (.one .snd decodeConditions)))
    (Display.sections TT.cat.power.power Categories.square
      (powMap TT.cat.power (powMap TT.cat TT.objects))) := decoderInner Γ

example : Judges Γ (.one .snd (.one .snd (.one .snd decodeConditions)))
    (Display.sections TT.cat.power lifts (powMap TT.cat TT.objects)) := decoderCoherent Γ

example (hx : Judges (Γ.lock .flat) x (.univ 1)) :
    Judges Γ (global x) (equivType (.one .flat (x.fn TT.cat))
      (.one .flat (Display.total (x.fn (.univ 0)) (tests x)))) :=
  globalTyped hx

example : Judges .empty universal statement := universalTyped _

#print axioms RSTT.FlatParameters.Categories.decoder
#print axioms RSTT.FlatParameters.Categories.universalTyped
