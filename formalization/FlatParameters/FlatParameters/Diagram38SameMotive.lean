import FlatParameters.Diagram38

/-! Path induction varies the entire family before the second choice of lifts is introduced. -/
namespace RSTT.FlatParameters.Derivation.Diagram38
open TT
open RelativeGluing (Product Map Glue sub_Map sub_Product sub_Glue productTyped)
open GlueLift (Preserves)
open Glue36
open Glue36.Applied (args)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000


namespace Change
def base (x : Expr) := (Product x).fn (.univ 0)
def fiber (x a : Expr) := Categories.coherent (Product x) a
def choose (x a : Expr) :=
  Expr.bind .lam (fiber x a) (decode (x.wk 0) (a.wk 0) (.var 0))
def goal (x d a : Expr) :=
  Expr.bind .pi (fiber x a) (.two .ident (d.wk 0) (decode (x.wk 0) (a.wk 0) (.var 0)))
def atInput (x d : Expr) := goal (x.wk 0) (d.wk 0) (.var 0)
theorem sub_base (s : Sub) (x : Expr) : sub s (base x) = base (sub s x) := by
  simp only [base,sub_fn,sub_Product,sub]
theorem sub_fiber (s : Sub) (x a : Expr) :
    sub s (fiber x a) = fiber (sub s x) (sub s a) := by
  simp only [fiber,Applied.subCoherent,sub_Product]
theorem sub_goal (s : Sub) (x d a : Expr) :
    sub s (goal x d a) = goal (sub s x) (sub s d) (sub s a) := by
  simp only [goal,sub,sub_fiber,sub_wk,sub_decode]; rfl
theorem applyGoal (x d a : Expr) : Expr.subst 0 a (atInput x d) = goal x d a := by
  rw [atInput,← sub_replace,sub_goal,sub_replace,Expr.sub_wk,sub_replace,Expr.sub_wk]
  rfl
theorem order (x a w : Expr) :
    Expr.subst 0 w (decode (x.wk 0) (a.wk 0) (.var 0)) = decode x a w := by
  rw [← sub_replace,sub_decode,sub_replace,Expr.sub_wk,sub_replace,Expr.sub_wk]
  rfl
theorem compute (x a w : Expr) : Conv (.two .app (choose x a) w) (decode x a w) :=
  .trans .beta (by rw [order]; exact .refl _)

variable {Γ : Env} {x a d w h e v : Expr}
theorem wkBase (x : Expr) : (base x).wk 0 = base (x.wk 0) := by
  simp only [wk_subst,sub_base]
theorem wkFiber (x a : Expr) : (fiber x a).wk 0 = fiber (x.wk 0) (a.wk 0) := by
  simp only [wk_subst,sub_fiber]
theorem arrowWk (x : Expr) : (x.fn arrowType).wk 0 = (x.wk 0).fn arrowType := by
  rw [wk_fn]; rfl
theorem sort (hx : Judges Γ x (.univ 1)) (ha : Judges Γ a (base x)) :
    Judges Γ (fiber x a) (.univ 1) :=
  Categories.coherentTyped (productTyped hx) ha
theorem familyWk (ha : Judges Γ a (base x)) (t : Expr) :
    Judges (Γ.bind t) (a.wk 0) (base (x.wk 0)) := by
  have p := ha.wk t
  rw [wkBase] at p
  exact p
theorem current (Γ : Env) (x a : Expr) :
    Judges (Γ.bind (fiber x a)) (.var 0) (fiber (x.wk 0) (a.wk 0)) := by
  rw [← wkFiber]; exact .here
theorem chooseTyped (hx : Judges Γ x (.univ 1)) (ha : Judges Γ a (base x)) :
    Judges Γ (choose x a) ((fiber x a).fn (x.fn arrowType)) := by
  rw [Expr.fn,arrowWk]
  exact .lam (sort hx ha) (decodeTyped (hx.wk _) (familyWk ha _) (current Γ x a))
theorem goalTyped (hx : Judges Γ x (.univ 1)) (hd : Judges Γ d (x.fn arrowType))
    (ha : Judges Γ a (base x)) : Judges Γ (goal x d a) (.univ 1) := by
  have e := hd.wk (fiber x a)
  rw [arrowWk] at e
  exact .pi (sort hx ha) (.ident ((hx.wk _).fn (arrowTypeTyped _)) e
    (decodeTyped (hx.wk _) (familyWk ha _) (current Γ x a)))
theorem motiveTyped (hx : Judges Γ x (.univ 1)) (hd : Judges Γ d (x.fn arrowType)) :
    Judges (Γ.bind (base x)) (atInput x d) (.univ 1) := by
  have e := hd.wk (base x)
  have q := Judges.here (Γ:=Γ) (a:=base x)
  rw [arrowWk] at e
  rw [wkBase] at q
  exact goalTyped (hx.wk _) e q
end Change

end RSTT.FlatParameters.Derivation.Diagram38
