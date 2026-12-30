import FlatParameters.NullMap
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace Push
open TT.Form TT.Induction


def po := binary .pushout
def left := binary .left
def post (a f g : Form) := lam a fun x => app f (app g x)
def twice (f a b : Form) := app (app f a) b
def three (f a b c : Form) := app (twice f a b) c
def joinAt (j p a l r f g z u v q : Form) :=
  app (three (twice (three (app j p) a l r) f g) z u v) q
def backAt (k t s z e w v p h : Form) :=
  twice (three (three k t s z) e w v) p h
def nextAgreement (i : Nat) (a t z e w u g b h r β : Form) :=
  lam a fun x => chain i z (app w (app e (app g x))) (app u (app g x)) (app b (app h x))
    (atArg t z r (app g x)) (app β x)

def caps (a f g h : Form) := po (post a (left f h) g) h
def assumptions (i : Nat) (bind : Bind)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form →
      Form → Form → Form → Form → Form → Form) :=
  bind (pushout i) fun p =>
  bind (U i) fun a => bind (U i) fun t => bind (U i) fun c =>
  bind (arr a t) fun f => bind (arr a t) fun g => bind (arr a c) fun h =>
  bind (U i) fun z => bind (arr t z) fun u =>
  bind (arr c z) fun b => bind (arr c z) fun d =>
  bind (agreement a f h u b) fun α => bind (agreement a g h u d) fun β =>
  bind (nullity (caps a f g h) z) (body p a t c f g h z u b d α β)

def capsType (i : Nat) := assumptions i all fun _ _ t _ _ _ _ z u _ _ _ _ _ => null t z u
def capsInput (i : Nat) := arr (joinType i) (arr (backType i) (capsType i))
def capsBody (i : Nat) := lam (joinType i) fun j => lam (backType i) fun k =>
  assumptions i lam fun p a t c f g h z u b d α β n =>
    let s := po f h
    let e := left f h
    let g' := post a e g
    let y := caps a f g h
    let v := joinAt j p a t c f h z u b α
    let w := fst v
    let r := fst (snd v)
    let next := nextAgreement i a t z e w u g d h r β
    let v' := joinAt j p a s c g' h z w d next
    let m := backAt k s y z (left g' h) (fst v') w (fst (snd v')) (app n (fst v'))
    backAt k t s z e w u r m

theorem capsBodyChecked :
    Every .empty (capsBody 0 0) (capsInput 0 0) :=
  validate (by unfold accepts; decide +kernel)


def capsTerm (i : Nat) := twice (capsBody i) (joinTerm i) (back i)
theorem capsChecked : Every .empty (capsTerm 0 0) (capsType 0 0) :=
  (capsBodyChecked.app joinTermChecked).app backChecked

end Push
end RSTT.FlatParameters.Derivation
