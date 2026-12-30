import FlatParameters.VertexTwo

/-! A single step of vertex detection. If f(v) ≤ g(v), and
the comparisons obtained by inserting a coordinate are available,
one can replace the cut f(x) ≤ u by the next cut f(x) ≤ l. -/

namespace RSTT.FlatParameters.Probes.Threshold
open TT TT.Form TT.Induction Derivation Derivation.Disjunction Derivation.Horn
  Derivation.GluingHorn
set_option maxRecDepth 24000
set_option maxHeartbeats 3800000

def assoc (a m : Form) := all a fun x => all a fun y => all a fun z =>
  eq (two m (two m x y) z) (two m x (two m y z))
def transitive := all (U 0) fun a => all (op a) fun m =>
  arr (assoc a m) (all a fun x => all a fun y => all a fun z =>
    arr (ord m x y) (arr (ord m y z) (ord m x z)))
def trans := lam (U 0) fun a => lam (op a) fun m => lam (assoc a m) fun h =>
  lam a fun x => lam a fun y => lam a fun z =>
  lam (ord m x y) fun u => lam (ord m y z) fun v =>
    let l := two m x z
    let r := two m (two m x y) z
    let t := two m x (two m y z)
    let p := back 0 a r l (ap (lam a fun i => two m i z) u)
    let q := chain 0 a t (two m x y) x (ap (app m x) v) u
    chain 0 a l t x (chain 0 a l r t p (three h x y z)) q

def params (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form →
      Form → Form → Form → Form → Form) :=
  bind (U 0) fun a => bind a fun b => bind a fun e => bind (op a) fun m =>
  bind (assoc a m) fun t => bind (lowerBound a b m) fun s => bind (upperBound a e m) fun r =>
  bind (GluingHorn.set a) fun k => bind a fun x => bind a fun y => bind a fun u =>
  bind a fun l => bind a fun c => bind a (body a b e m t s r k x y u l c)

def stepRule := params all fun _ b e m _ _ _ _ x y u l c d =>
  arr (ord m c d) (arr (either (ord m x l) (ord m e c))
    (arr (either (ord m d b) (ord m u y))
      (arr (arr (ord m x l) (ord m x y)) (arr (ord m x u) (ord m x y)))))

def stepTerm := lam transitive fun go => lam (result 0) fun cases =>
  params lam fun a b e m t s r k x y u l c d =>
  lam (ord m c d) fun h =>
  lam (either (ord m x l) (ord m e c)) fun left =>
  lam (either (ord m d b) (ord m u y)) fun right =>
  lam (arr (ord m x l) (ord m x y)) fun next =>
  lam (ord m x u) fun old =>
    let rel := ord m x y
    let unique := two k (two m x y) x
    let eliminate := fun p q f g w =>
      three (five cases p q rel f g) (const p unique) (const q unique) w
    let tr := five (three go a m t)
    let useTop := lam (ord m e c) fun high =>
      let byBottom := lam (ord m d b) fun low =>
        let i := tr x e c (app r x) high
        let j := tr c d b h low
        tr x b y (tr x c b i j) (app s y)
      let byBound := lam (ord m u y) fun r => tr x u y old r
      eliminate (ord m d b) (ord m u y) byBottom byBound right
    eliminate (ord m x l) (ord m e c) next useTop left

def stepInputs := arr transitive (arr (result 0) stepRule)

theorem transChecked : Every .empty (trans 0) (transitive 0) :=
  validate (by unfold accepts; decide +kernel)
theorem stepChecked : Every .empty (stepTerm 0) (stepInputs 0) :=
  validate (by unfold accepts; decide +kernel)

def operation := evaluate (evaluate (evaluate (evaluate
  (evaluate (stepTerm 0) (trans 0) (Disjunction.choice 0)) (I 0) (lo 0)) (hi 0) (meet 0))
  (.basic .meetAssoc) (.basic .botLe)) (.basic .leTop) (.basic .intervalSet)

def below (x y : Expr) := Expr.two .ident (evaluate (.basic .meet) x y) x
def before (x l c : Expr) := disjoin (below x l) (below (.basic .hi) c)
def beyond (d u y : Expr) := disjoin (below d (.basic .lo)) (below u y)
def cut (x y u : Expr) := (below x u).fn (below x y)
def operationType (x y u l c d : Expr) := (below c d).fn ((before x l c).fn
  ((beyond d u y).fn ((cut x y l).fn (cut x y u))))

abbrev eye := Expr.basic .interval
def span : Nat → Env
| 0 => .empty
| n+1 => (span n).bind eye

theorem coordinate {i n : Nat} (h : i < n) : Judges (span n) (.var i) eye := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => exact Judges.here (Γ:=span n) (a:=eye)
    | succ i => exact (ih (i:=i) (by omega)).wk eye

def opened := evaluate (evaluate (evaluate operation (.var 5) (.var 4)) (.var 3) (.var 2))
  (.var 1) (.var 0)
theorem openedTyped : Judges (span 6) opened
    (operationType (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)) := by
  have t : Judges (span 6) (stepTerm 0) (stepInputs 0) := stepChecked.closed 0 _
  have r := (t.app (transChecked.closed 0 _)).app (Disjunction.choiceTyped _ 0)
  have w := (((r.app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app (.basic .meet)
  have j := (((w.app (.basic .meetAssoc)).app (.basic .botLe)).app (.basic .leTop)).app
    (.basic .intervalSet)
  have l := ((j.app (coordinate (i:=5) (by decide))).app
    (coordinate (i:=4) (by decide))).app (coordinate (i:=3) (by decide))
  exact ((l.app (coordinate (i:=2) (by decide))).app
    (coordinate (i:=1) (by decide))).app (coordinate (i:=0) (by decide))

end RSTT.FlatParameters.Probes.Threshold
