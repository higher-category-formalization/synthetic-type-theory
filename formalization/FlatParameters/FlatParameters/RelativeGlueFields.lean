import FlatParameters.RelativeGlueInput

/-! The two pointwise predicates of the output are inherited
from the fibers separately. Rezk uses the actual walking equivalence. -/
namespace RSTT.FlatParameters.Derivation.RelativeGluing
open TT TT.Form TT.Induction Disjunction Horn
open GluingHorn (simpleCode hornCode)
set_option maxRecDepth 25000
set_option maxHeartbeats 4100000

def retains (s : Form) := all (U 0) fun f => all (U 0) fun g => all (arr f g) fun h =>
  arr (app s f) (arr (app s g) (all (U 0) fun w => app s (glued f g h w)))

def simplexAt := all (U 0) fun a => all (GluingHorn.op a) fun m =>
  retains (lam (U 0) (GluingHorn.simple a m))
def simplicialTerm := lam localGlued fun gl => lam (U 0) fun a => lam (GluingHorn.op a) fun m =>
  lam (U 0) fun f => lam (U 0) fun g => lam (arr f g) fun h =>
  lam (GluingHorn.simple a m f) fun u => lam (GluingHorn.simple a m g) fun v =>
  lam (U 0) fun w => lam a fun i => lam a fun j =>
    let d := either (ord m i j) (ord m j i)
    app (six gl d f g h (two u i j) (two v i j)) w

def rezkAt := all (U 0) fun t => retains (lam (U 0) (TT.localAt t))
def rezkTerm := lam localGlued fun gl => lam (U 0) (app gl)
def rezkCode := lam (U 0) TT.rezk

theorem simpChecked : Every .empty (simplicialTerm 0) (arr localGlued simplexAt 0) :=
  validate (by unfold accepts; decide +kernel)
theorem rezkChecked : Every .empty (rezkTerm 0) (arr localGlued rezkAt 0) :=
  validate (by unfold accepts; decide +kernel)

def simpOver := evaluate (.two .app (simplicialTerm 0) atGlued) (I 0) (GluingHorn.meet 0)
def rezkOver := evaluate (rezkTerm 0) atGlued (TT.walking 0)

theorem simpOverTyped (Γ : Env) : Judges Γ simpOver (retains simpleCode 0) := by
  have k : Judges Γ (simplicialTerm 0) (arr localGlued simplexAt 0) := simpChecked.closed 0 Γ
  exact ((k.app (atGluedTyped Γ)).app (.basic .interval)).app (.basic .meet)

theorem rezkOverTyped (Γ : Env) : Judges Γ rezkOver (retains rezkCode 0) := by
  have k : Judges Γ (rezkTerm 0) (arr localGlued rezkAt 0) := rezkChecked.closed 0 Γ
  exact (k.app (atGluedTyped Γ)).app (closed TT.walking_typed Γ)

def tests (t x s r p f : Form) := Form.prod (atEach x s f)
  (Form.prod (atEach x r f) (GluingHorn.onAny t x f p))

def statement (n : Nat) (a t b s r p : Form) :=
  graph n all fun x f g h =>
    arr (tests t x s r p f) (arr (tests t x s r p g)
      (tests t (product x a) s r p (family x a b f g h)))

def termParams (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun a => bind (U 0) fun t => bind a fun b =>
  bind (arr (U 0) (U 0)) fun s => bind (arr (U 0) (U 0)) fun r =>
  bind (arr (arrow t) (U 0)) (body a t b s r)

def finalArgs (n : Nat) := termParams all fun a t b s r p =>
  arr (retains s) (arr (retains r)
    (arr (innerRule n a t b s p) (statement n a t b s r p)))

def combine (n : Nat) := termParams lam fun a t b s r p =>
  lam (retains s) fun simple => lam (retains r) fun complete =>
  lam (innerRule n a t b s p) fun inner =>
  graph n lam fun x f g h =>
    lam (tests t x s r p f) fun u => lam (tests t x s r p g) fun v =>
      let c := product x a
      let y := family x a b f g h
      let each := fun rule m l => lam c fun z =>
        let i := fst z
        six rule (app f i) (app g i) (app h i) (app m i) (app l i) (eq (snd z) b)
      let e := each simple (fst u) (fst v)
      let d := each complete (fst (snd u)) (fst (snd v))
      let k := four (four inner x f g h) (fst u) (fst v) (snd (snd u)) (snd (snd v))
      pair (tests t c s r p y) e
        (pair (Form.prod (atEach c r y) (GluingHorn.onAny t c y p)) d k)

theorem combineSmall : Every .empty (combine 0 0) (finalArgs 0 0) :=
  validate (by unfold accepts; decide +kernel)
theorem combineLarge : Every .empty (combine 1 0) (finalArgs 1 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.RelativeGluing
