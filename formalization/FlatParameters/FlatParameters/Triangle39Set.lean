import FlatParameters.Triangle39Wedge

/-! A retract of a pair of sets is a set. Compare the two projected paths and recover the original path by induction. -/
namespace RSTT.FlatParameters.Derivation.Triangle39
open TT
open RelativeGluing (Product sub_Product productTyped)
open Triangle (I shape first second shapeTyped)
set_option maxRecDepth 32000
set_option maxHeartbeats 3400000
set_option pp.maxSteps 1500
variable {Γ : Env} {x u a b i j z t p : Expr}
def isSet := Relative.isSet
namespace SetProof
open TT.Form TT.Induction Disjunction
def diagram (k : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun s => k (U 0) fun d => k (arr d s) fun f => k (arr d s) fun g =>
  k (arr s (arr s d)) fun m => k (all d fun x => eq x (two m (app f x) (app g x))) (body s d f g m)
def core (s d f g m r x y u v : Form) :=
  let a := app f x
  let b := app g x
  let c := app f y
  let e := app g y
  let i := two m a b
  let j := two m c b
  let k := two m c e
  let l := ap (lam s fun z => two m z b) u
  let w := ap (app m c) v
  let h := chain 0 d i j k l w
  let t := Disjunction.back 0 d x i (app r x)
  let q := Disjunction.back 0 d y k (app r y)
  chain 0 d x k y (chain 0 d x i k (Disjunction.back 0 d i x t) h) q
def norm (s d f g m r x y p : Form) := core s d f g m r x y (ap f p) (ap g p)
def result := diagram all fun s d f g m r =>
  all d fun x => all d fun y => all (eq x y) fun p => eq (norm s d f g m r x y p) p
def action := diagram lam fun s d f g m r =>
  lam d fun x => lam d fun y => lam (eq x y) fun p =>
    let a := two m (app f x) (app g x)
    let h := Disjunction.back 0 d x a (app r x)
    induction 0 d x (lam d fun z => lam (eq x z) fun q => eq (norm s d f g m r x z q) q)
      (Disjunction.undo 0 d a x h) y p
def law (_s d f g : Form) :=
  all d fun x => all d fun y =>
    arr (eq (app f x) (app f y)) (arr (eq (app g x) (app g y)) (eq x y))
def recover (d f g k : Form) := all d fun x => all d fun y => all (eq x y) fun p =>
  eq (four k x y (ap f p) (ap g p)) p
def criterion := all (U 0) fun s => all (U 0) fun d => all (arr d s) fun f => all (arr d s) fun g =>
  all (law s d f g) fun k => arr (recover d f g k) (arr (isSet s) (isSet d))
def criterionProof := lam (U 0) fun s => lam (U 0) fun d => lam (arr d s) fun f => lam (arr d s) fun g =>
  lam (law s d f g) fun k => lam (recover d f g k) fun t =>
  lam (isSet s) fun h => lam d fun x => lam d fun y =>
  lam (eq x y) fun p => lam (eq x y) fun q =>
    let a := four k x y (ap f p) (ap g p)
    let b := four k x y (ap f q) (ap g q)
    let c := four k x y (ap f q) (ap g p)
    let left := four h (app f x) (app f y) (ap f p) (ap f q)
    let right := four h (app g x) (app g y) (ap g p) (ap g q)
    let l := ap (lam (eq (app f x) (app f y)) fun z =>
      four k x y z (ap g p)) left
    let e := ap (lam (eq (app g x) (app g y)) (four k x y (ap f q))) right
    let k := chain 0 (eq x y) a c b l e
    let u := chain 0 (eq x y) p a b (Disjunction.back 0 (eq x y) a p (three t x y p)) k
    chain 0 (eq x y) p b q u (three t x y q)
def compare := diagram all fun s d _ _ _ _ => arr (isSet s) (isSet d)
def compareProof := lam criterion fun check => lam result fun t => diagram lam fun s d f g m r =>
  let h := lam d fun x => lam d fun y => lam (eq (app f x) (app f y)) fun p =>
    lam (eq (app g x) (app g y)) (core s d f g m r x y p)
  six check s d f g h (six t s d f g m r)
theorem criterionChecked : Every .empty (criterionProof 0) (criterion 0) :=
  validate (by unfold accepts; decide +kernel)
theorem actionChecked : Every .empty (action 0) (result 0) :=
  validate (by unfold accepts; decide +kernel)
theorem compareChecked : Every .empty (compareProof 0) (arr criterion (arr result compare) 0) :=
  validate (by unfold accepts; decide +kernel)
def rule := evaluate (compareProof 0) (criterionProof 0) (action 0)
theorem ready : Every .empty rule (compare 0) := (compareChecked.app criterionChecked).app actionChecked
end SetProof

def proj₁ := Expr.bind .lam shape (first (.var 0))
def proj₂ := Expr.bind .lam shape (second (.var 0))
def shapeSetOp := Expr.two .app (evaluate (evaluate (evaluate SetProof.rule I shape)
  proj₁ proj₂) joinPair projectPath) (.basic .intervalSet)
theorem shapeSet (Γ : Env) : Judges Γ shapeSetOp (isSet TT.simplex 0) := by
  have h : Judges (Γ.bind shape) (.var 0) shape := .here
  have k := ((RelativeGluing.specialize SetProof.ready Γ).app (.basic .interval)).app (shapeTyped Γ)
  have v := (k.app (.lam (shapeTyped Γ) h.fst)).app (.lam (shapeTyped Γ) h.snd.fst)
  have r := v.app (joinPairTyped Γ)
  have z : Judges ((Γ.bind shape).bind shape) (.var 0) shape := .here
  have i : Judges (Γ.bind shape) proj₁ (shape.fn I) := .lam (shapeTyped _) z.fst
  have j : Judges (Γ.bind shape) proj₂ (shape.fn I) := .lam (shapeTyped _) z.snd.fst
  have e : Judges Γ projectPath (.bind .pi shape
      (.two .ident (.var 0) (coordinates (.two .app proj₁ (.var 0)) (.two .app proj₂ (.var 0))))) :=
    (projectPathTyped Γ).conv (.pi (shapeTyped Γ) (.ident (shapeTyped _) h
      (coordinatesTyped (i.applyFn h) (j.applyFn h))))
      (.bind (.refl _) (.two (.refl _) (.two (.two (.refl _) (.symm .beta)) (.symm .beta))))
  exact (r.app e).app (.basic .intervalSet)

end RSTT.FlatParameters.Derivation.Triangle39
