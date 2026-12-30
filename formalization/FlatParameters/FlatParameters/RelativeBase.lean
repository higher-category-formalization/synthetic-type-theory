import FlatParameters.RelativeLocal

namespace RSTT.FlatParameters.Derivation.Relative
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000

def predicate (a b j t : Form) :=
  lam (arr b t) fun h => lam (arr b t) fun u =>
    lam (faces a b j t h u) (extension a b j h u)

def base :=
  params lam fun a b j t _ =>
  lam (arr b t) fun u =>
    pair (extension a b j u u (pointed a (app (res a b j t) u))) (pointed b u)
      (lam a fun i => refl (refl (app u (app j i))))

def baseRawType :=
  params all fun a b j t _ => all (arr b t) fun u => extension a b j u u (pointed a (app (res a b j t) u))

theorem baseRawChecked : Every .empty (base 0) (baseRawType 0) :=
  validate (by unfold accepts; decide +kernel)

def baseType := params all fun a b j t _ => baseCase a b j t (predicate a b j t)
theorem baseTypeTyped : Every .empty (baseType 0) (.univ 1) :=
  validate (by unfold accepts; decide +kernel)

theorem baseBeta : Conv (baseType 0) (baseRawType 0) := by
  iterate 6 apply Conv.bind (Conv.refl _)
  apply Conv.trans (.two (.two .beta (.refl _)) (.refl _))
  apply Conv.trans (.two .beta (.refl _))
  exact .beta

theorem baseChecked : Every .empty (base 0) (baseType 0) :=
  baseRawChecked.conv baseTypeTyped baseBeta.symm

end RSTT.FlatParameters.Derivation.Relative
