import FlatParameters.UnaryJoint

/-! The two faces of the comparison predicate cover it jointly.
They need not be disjoint. Use the fact that their disjunction is
truncated to remove the dependence on a witness inside a branch. -/

namespace RSTT.FlatParameters.Probes.Comparison
open TT TT.Form TT.Induction Derivation Derivation.Disjunction Derivation.Horn
  Derivation.GluingHorn
set_option maxRecDepth 25000
set_option maxHeartbeats 4400000

def pairs (a : Form) := Form.prod a a
def leAt (m z : Form) := ord m (fst z) (snd z)
def geAt (m z : Form) := ord m (snd z) (fst z)
def test (m z : Form) := either (leAt m z) (geAt m z)
def domain (a m : Form) := Form.sum (pairs a) (test m)
def left (a m : Form) := Form.sum (pairs a) (leAt m)
def right (a m : Form) := Form.sum (pairs a) (geAt m)
def inn (i m z : Form) := two i (leAt m z) (geAt m z)
def incL (i a m : Form) := lam (left a m) fun u =>
  pair (domain a m) (fst u) (app (fst (inn i m (fst u))) (snd u))
def incR (i a m : Form) := lam (right a m) fun u =>
  pair (domain a m) (fst u) (app (snd (inn i m (fst u))) (snd u))
def sect (x p f : Form) := all x fun z => app p (app f z)

def joint (x y a f g : Form) := all (arr a (U 0)) fun p =>
  arr (predProp a p) (arr (sect x p f) (arr (sect y p g) (all a (app p))))

def rule := all (introType 0) fun i => all (U 0) fun a => all (op a) fun m =>
  joint (left a m) (right a m) (domain a m) (incL i a m) (incR i a m)

def term := lam (result 0) fun choose => lam mereEither fun prop =>
  lam (introType 0) fun i => lam (U 0) fun a => lam (op a) fun m =>
  let d := domain a m
  lam (arr d (U 0)) fun p => lam (predProp d p) fun c =>
  lam (sect (left a m) p (incL i a m)) fun l =>
  lam (sect (right a m) p (incR i a m)) fun r =>
  lam d fun w =>
    let build := lam (pairs a) fun z => lam (test m z) fun v =>
      let b := pair d z v
      let u := leAt m z
      let t := geAt m z
      let j := inn i m z
      let move := fun s h =>
        carry 0 (test m z) (lam (test m z) fun q => app p (pair d z q))
          s h v (four prop u t s v)
      let hl := lam u fun e => move (app (fst j) e) (app l (pair (left a m) z e))
      let hr := lam t fun e => move (app (snd j) e) (app r (pair (right a m) z e))
      three (five choose u t (app p b) hl hr) (const u (app c b)) (const t (app c b)) v
    binary .split w build

def inputs := arr (result 0) (arr mereEither rule)

/-- At the final split the family p is four binders back. -/
def annotate : Expr → Code
| .bind .lam a t => .bind .lam (embed a) (annotate t)
| .two .split w f => .casesOnPair (embed w) (.var 4) (embed f)
| t => embed t
def ready := (check (colimits 120) .empty (annotate (term 0)) (inputs 0)).isSome

theorem checked : Every .empty (term 0) (inputs 0) :=
  ((check (colimits 120) .empty (annotate (term 0)) (inputs 0)).get
    (by change ready = true; unfold ready; decide +kernel)).down

def testMap (arm : Form → Form → Form → Form) :=
  lam (introType 0) fun i => lam (U 0) fun a => lam (op a) (arm i a)
def testType (branch : Form → Form → Form) :=
  arr (introType 0) (all (U 0) fun a => all (op a) fun m => arr (branch a m) (domain a m))

theorem leftChecked : Every .empty (testMap incL 0) (testType left 0) :=
  validate (by unfold accepts; decide +kernel)
theorem rightChecked : Every .empty (testMap incR 0) (testType right 0) :=
  validate (by unfold accepts; decide +kernel)

def applyToInterval (t : Expr) := evaluate (.two .app t (introOp 0)) (I 0) (meet 0)
def X := left I meet 0
def Y := right I meet 0
def V := domain I meet 0
def L := incL (fun _ => introOp 0) I meet 0
def R := incR (fun _ => introOp 0) I meet 0
def jL := applyToInterval (testMap incL 0)
def jR := applyToInterval (testMap incR 0)
def combine := applyToInterval (evaluate (term 0) (Disjunction.choice 0) propEither)

theorem XTyped (Γ : Env) : Judges Γ X (.univ 0) := closed (TT.checked 80 rfl) Γ
theorem YTyped (Γ : Env) : Judges Γ Y (.univ 0) := closed (TT.checked 80 rfl) Γ
theorem VTyped (Γ : Env) : Judges Γ V (.univ 0) := closed (TT.checked 120 rfl) Γ

theorem jLTyped (Γ : Env) : Judges Γ jL (X.fn V) := by
  have t : Judges Γ (testMap incL 0) (testType left 0) := leftChecked.closed 0 Γ
  exact ((t.app (introTyped Γ 0)).app (.basic .interval)).app (.basic .meet)
theorem jRTyped (Γ : Env) : Judges Γ jR (Y.fn V) := by
  have t : Judges Γ (testMap incR 0) (testType right 0) := rightChecked.closed 0 Γ
  exact ((t.app (introTyped Γ 0)).app (.basic .interval)).app (.basic .meet)

def conclusion (x y a f g p : Expr) := (Test.pointwise a p).fn
  ((Display.sections x p f).fn ((Display.sections y p g).fn (Ext.pi a p)))

theorem sub_conclusion (s : Sub) (x y a f g p : Expr) :
    sub s (conclusion x y a f g p) =
      conclusion (sub s x) (sub s y) (sub s a) (sub s f) (sub s g) (sub s p) := by
  simp only [conclusion,sub_fn,Test.sub_pointwise,Display.sub_sections,Ext.sub_pi]

theorem jointTyped (Γ : Env) :
    Judges Γ combine (.bind .pi (V.fn (.univ 0))
      (conclusion (X.wk 0) (Y.wk 0) (V.wk 0) (L.wk 0) (R.wk 0) (.var 0))) := by
  have t : Judges Γ (term 0) (inputs 0) := checked.closed 0 Γ
  have u := ((t.app (Disjunction.choiceTyped Γ 0)).app (propEitherTyped Γ)).app (introTyped Γ 0)
  exact (u.app (.basic .interval)).app (.basic .meet)

theorem leftBeta : Conv jL L :=
  ((conversion _ _ 90).get (by decide +kernel)).down
theorem rightBeta : Conv jR R :=
  ((conversion _ _ 90).get (by decide +kernel)).down

theorem sectConv {f g : Expr} (a p : Expr) (h : Conv f g) :
    Conv (Display.sections a p f) (Display.sections a p g) :=
  .bind (.refl _) (.two (.refl _) (.two (convWk h) (.refl _)))

theorem fnCongr {a b c d : Expr} (h : Conv a b) (k : Conv c d) : Conv (a.fn c) (b.fn d) :=
  .bind h (convWk k)

theorem compareJoint (Γ : Env) : Joint Γ X Y V jL jR := by
  intro p c l r hp hc hl hr
  have u := (jointTyped _).app hp
  rw [← sub_replace,sub_conclusion] at u
  simp only [sub_replace,Expr.sub_wk] at u
  have v := u.applyFn hc
  have a := Display.sectionsTyped (XTyped _) hp (jLTyped _)
  have b := Display.sectionsTyped (YTyped _) hp (jRTyped _)
  have w := v.conv (a.fn (b.fn (Ext.piTyped (VTyped _) hp)))
    (fnCongr (sectConv X p leftBeta.symm) (fnCongr (sectConv Y p rightBeta.symm) (.refl _)))
  exact ⟨_, (w.applyFn hl).applyFn hr⟩

theorem compareCubes (Γ : Env) (n : Nat) :
    Joint Γ (Transpose.cubes n X) (Transpose.cubes n Y) (Transpose.cubes n V)
      (Transpose.act n X jL) (Transpose.act n Y jR) :=
  jointCubes n (XTyped _) (YTyped _) (VTyped _) (jLTyped _) (jRTyped _) (compareJoint Γ)

end RSTT.FlatParameters.Probes.Comparison
