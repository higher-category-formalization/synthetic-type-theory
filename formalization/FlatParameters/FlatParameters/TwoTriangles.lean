import FlatParameters.TwoCaps
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace Push
open TT.Form TT.Induction


def shape (a f g d h : Form) :=
  caps a (post a (left f g) d) (post a (binary .right f g) d) h

def triangles (i : Nat) (bind : Bind)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form →
      Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  bind (pushout i) fun p =>
  bind (U i) fun a => bind (U i) fun t => bind (U i) fun c =>
  bind (arr a t) fun f => bind (arr a t) fun g => bind (arr a t) fun d =>
  bind (arr a c) fun h => bind (U i) fun z =>
  bind (locality (shape a f g d h) z) fun rz =>
  bind (arr t z) fun u => bind (arr t z) fun v =>
  bind (arr c z) fun b => bind (arr c z) fun w =>
  bind (agreement a f g u v) fun q =>
  bind (agreement a d h u b) fun α =>
  bind (agreement a d h v w) (body p a t c f g d h z rz u v b w q α)

def trianglesType (i : Nat) := triangles i all fun _ _ t _ _ _ _ _ z _ u _ _ _ _ _ _ => null t z u
def trianglesInput (i : Nat) := arr (joinType i) (arr (backType i)
  (arr (capsType i) (arr (constantType i) (trianglesType i))))

def trianglesBody (i : Nat) :=
  lam (joinType i) fun j => lam (backType i) fun k =>
  lam (capsType i) fun m => lam (constantType i) fun n =>
  triangles i lam fun p a t c f g d h z rz u v b w q α β =>
    let s := po f g
    let e := left f g
    let e' := binary .right f g
    let y := joinAt j p a t t f g z u v q
    let r := fst y
    let ex := fst (snd y)
    let ey := snd (snd y)
    let l := post a e d
    let l' := post a e' d
    let x := nextAgreement i a t z e r u d b h ex α
    let x' := nextAgreement i a t z e' r v d w h ey β
    let sh := shape a f g d h
    let nn := three n sh z rz
    let z1 := three (three (app m p) a s c) l l' h
    let z2 := three (three (app z1 z) r b w) x x' nn
    backAt k t s z e r u ex z2

theorem trianglesBodyChecked :
    Every .empty (trianglesBody 0 0) (trianglesInput 0 0) :=
  validate (by unfold accepts; decide +kernel)


def trianglesTerm (i : Nat) :=
  twice (twice (trianglesBody i) (joinTerm i) (back i)) (capsTerm i) (constantTerm i)

theorem trianglesChecked : Every .empty (trianglesTerm 0 0) (trianglesType 0 0) :=
  (((trianglesBodyChecked.app joinTermChecked).app backChecked).app capsChecked).app
    constantTermChecked

end Push
end RSTT.FlatParameters.Derivation
