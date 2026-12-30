import FlatParameters.TriangleFacesFixed

/-! Transport the restriction test along the common-vertex comparison. The local predicate is unchanged. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Triangular
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

def restrictSquare (i m d : Form) :=
  lam i fun x => lam i fun y => lam (ord m y x) fun _ => two d x y
def plainMark (b m v r h d : Form) :=
  let l := app v b
  let z := app r b
  plain (ord m b b) (two d b b) l z (four h b b l z)

def predicateAt (f i b m v r h d q : Form) :=
  two (six f i b m v r h) d q

def via (bind : Disjunction.Binder)
    (k : Form → Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun p => bind (U 0) fun a => bind p fun l => bind p fun r =>
  bind (eq l r) fun u => bind (arr (matching p (constLine p a) l r) (U 0)) (k p a l r u)
def onConstants := lam computationType fun comp =>
  via lam fun p a l r u test =>
  let b := matching p (constLine p a) l r
  let x := plain p a l r u
  let y := compare p (constLine p a) l r u
  let c := five comp p a l r u
  lam (app test x) fun z => carry 0 b test x z y (back 0 b y x c)
def onConstantsType := via all fun p a l r u test =>
  arr (app test (plain p a l r u)) (app test (compare p (constLine p a) l r u))

theorem onConstantsChecked : Every .empty (onConstants 0) (arr computationType onConstantsType 0) :=
  validate (by unfold accepts; decide +kernel)

def along := app onConstants computation
theorem alongReady : Every .empty (along 0) (onConstantsType 0) :=
  onConstantsChecked.app computationChecked

end RSTT.FlatParameters.Derivation.Promotion.Triangular
