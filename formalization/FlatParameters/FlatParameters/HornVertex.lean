import FlatParameters.HornTurning

namespace RSTT.FlatParameters.Derivation.Seam
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 18000
set_option maxHeartbeats 4800000

/-! Compare the two restriction paths after changing the proof
of the order relation at the common vertex. -/

def cornerLaw (a x y p f i j q b c : Form) :=
  eq (chain 0 a (app f i) x y c p)
    (chain 0 a (app f i) (app f j) y (ap f q) b)

def vertexArgs (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun r => bind (U 0) fun a => bind (arr r a) fun f =>
  bind a fun x => bind a fun y => bind (eq x y) fun p =>
  bind (all r fun u => eq (app f u) y) fun b =>
  bind r fun i => bind r fun j => bind (eq i j) fun q =>
  bind (eq (app f i) x) fun c =>
  bind (eq (chain 0 a (app f i) y x (app b i) (reverseAt a x y p)) c)
    (body r a x y p f i j q b c)

def vertexTerm :=
  lam turnType fun d => lam compareBasesType fun k =>
  vertexArgs lam fun r a x y p f i j q b c h =>
    let v := three (five d a x y p (app f i)) (app b i) c h
    let w := three (five k r a f y b) i j q
    chain 0 (eq (app f i) y) (chain 0 a (app f i) x y c p) (app b i)
      (chain 0 a (app f i) (app f j) y (ap f q) (app b j)) v w

def vertexType := vertexArgs all fun _ a x y p f i j q b c _ =>
  cornerLaw a x y p f i j q (app b j) c

def vertexInputs := arr turnType (arr compareBasesType vertexType)
theorem vertexChecked : Every .empty (vertexTerm 0) (vertexInputs 0) :=
  validate (by unfold accepts; decide +kernel)

def vertex := two vertexTerm turn compareBases
theorem vertexReady : Every .empty (vertex 0) (vertexType 0) :=
  (vertexChecked.app turnChecked).app compareBasesChecked

end RSTT.FlatParameters.Derivation.Seam
