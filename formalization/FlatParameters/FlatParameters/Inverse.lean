import FlatParameters.Action

/-! Invert an arbitrary function with contractible fibers in an open
context. The two inverse laws specialize to the action of Axiom 8. -/
namespace RSTT.FlatParameters
open TT LICS.Mode
variable {Γ : Env} {a b d r x y f p : Expr} {i j : Nat}


theorem sub_contraction (s : Sub) (d : Expr) :
    sub s (contraction d) = contraction (sub s d) := by
  simp only [contraction, sub, sub_wk]; rfl

theorem contracts (hp : Judges Γ p (invertible d r f)) (hy : Judges Γ y r) :
    Judges Γ (.two .app p y) (contraction (fiber d f y)) := by
  have z := hp.app hy
  rw [← sub_replace, sub_contraction, sub_fiber, sub_replace, Expr.sub_wk,
    sub_replace (Expr.wk 0 f), Expr.sub_wk] at z
  exact z

theorem inverseAt (hp : Judges Γ p (invertible d r f)) (hy : Judges Γ y r) :
    Judges Γ (inverseTerm p y) d :=
  .fst (.fst (contracts hp hy))

theorem rightLaw (hp : Judges Γ p (invertible d r f)) (hy : Judges Γ y r) :
    Judges Γ (counitPath p y) (.two .ident (.two .app f (inverseTerm p y)) y) := by
  have z := Judges.snd (Judges.fst (contracts hp hy))
  simp only [Expr.subst, Expr.sub_wk] at z
  exact z

theorem fiberLaw (hp : Judges Γ p (invertible d r f)) (hy : Judges Γ y r)
    (v : Judges Γ x (fiber d f y)) :
    Judges Γ (.two .app (.one .snd (.two .app p y)) x) (.two .ident (chosen p y) x) := by
  have z := Judges.snd (contracts hp hy)
  rw [Expr.subst, Expr.sub_wk] at z
  have k := z.app v
  change Judges Γ _ (.two .ident (Expr.subst 0 x (Expr.wk 0 (chosen p y))) x) at k
  rw [Expr.sub_wk] at k
  exact k

def canonical (d f x : Expr) :=
  let y := Expr.two .app f x
  Expr.pack (fiber d f y) x (.one .refl y)
def project (d f x : Expr) :=
  Expr.bind .lam (fiber d f (.two .app f x)) (.one .fst (.var 0))
def leftPath (d f p x : Expr) :=
  Expr.two .ap (project d f x)
    (.two .app (.one .snd (.two .app p (.two .app f x))) (canonical d f x))

theorem leftLaw (hd : Judges Γ d (.univ i)) (hr : Judges Γ r (.univ j))
    (hf : Judges Γ f (d.fn r)) (hp : Judges Γ p (invertible d r f)) (hx : Judges Γ x d) :
    Judges Γ (leftPath d f p x) (.two .ident
      (.two .app (project d f x) (chosen p (.two .app f x)))
      (.two .app (project d f x) (canonical d f x))) := by
  let y := Expr.two .app f x
  let t := fiber d f y
  have u := hf.applyFn hx
  have w := fiberTyped hd hr hf u
  have c : Judges Γ (canonical d f x) t := by
    refine Judges.pack w hx ?_
    rw [Expr.subst, Expr.sub_wk, Expr.subst, Expr.sub_wk]
    exact .refl u
  have q : Judges (Γ.bind t) (.var 0) (Expr.wk 0 t) := .here
  have l : Judges Γ (project d f x) (Expr.fn t d) := .lam w (.fst q)
  exact .ap l (.fst (contracts hp u)) c (fiberLaw hp u c)

theorem leftStart : Red (.two .app (project d f x) (chosen p (.two .app f x)))
    (inverseTerm p (.two .app f x)) :=
  .beta

theorem leftEnd : Red (.two .app (project d f x) (canonical d f x)) x :=
  .trans .beta .fst

def backwards (r p : Expr) := Expr.bind .lam r (inverseTerm (p.wk 0) (.var 0))

theorem inverseMap (hr : Judges Γ r (.univ j)) (hp : Judges Γ p (invertible d r f)) :
    Judges Γ (backwards r p) (r.fn d) := by
  have k : Judges (Γ.bind r) (p.wk 0) (invertible (d.wk 0) (r.wk 0) (f.wk 0)) := by
    have z := hp.ren (RenOK.weak (μ:=plain) (b:=r))
    simp only [invertible, contraction, rename, ren_fiber, ren_wk] at z
    simp only [rename_succ] at z
    exact z
  exact .lam hr (inverseAt k .here)

theorem backwardsBeta : Red (.two .app (backwards r p) y) (inverseTerm p y) := by
  apply Red.trans Red.beta
  simp only [inverseTerm, chosen, Expr.subst, Expr.sub_wk]
  exact .refl _

section
variable (ha : Judges (Γ.lock .flat) a (.univ i)) (hb : Judges (Γ.lock .flat) b (.univ j))
include ha hb
local notation "P" => Expr.two Binary.tiny a b
local notation "D" => source a b
local notation "R" => target a b
local notation "F" => action a b

theorem inverseTyped : Judges Γ (backwards R P) (Expr.fn R D) :=
  inverseMap (targetTyped ha hb) (.tiny ha hb)

theorem rightTriangle (hy : Judges Γ y R) :
    Judges Γ (counitPath P y) (.two .ident (.two .app F (inverseTerm P y)) y) :=
  rightLaw (.tiny ha hb) hy

theorem leftTriangle (hx : Judges Γ x D) :
    Judges Γ (leftPath D F P x) (.two .ident
      (.two .app (project D F x) (chosen P (.two .app F x)))
      (.two .app (project D F x) (canonical D F x))) :=
  leftLaw (sourceTyped ha hb) (targetTyped ha hb) (actionTyped ha hb) (.tiny ha hb) hx

def mate (a b f : Expr) :=
  Expr.one .out (inverseTerm (.two .tiny a b) (.one .introFlat f))

theorem mateTyped (hf : Judges (Γ.lock .flat) f (b.power.fn a)) :
    Judges Γ (mate a b f) (b.fn (.one .repr a)) :=
  .out (inverseAt (.tiny ha hb) (.introFlat hf))

theorem mateFlat (hf : Judges (Γ.lock .flat) f (b.power.fn a)) :
    Judges (Γ.lock .flat) (mate a b f) (b.fn (.one .repr a)) :=
  mateTyped ha.again hb.again hf.again

theorem betaMate (hf : Judges (Γ.lock .flat) f (b.power.fn a)) :
    Judges Γ (counitPath P (.one .introFlat f)) (.two .ident
      (.two .app F (inverseTerm P (.one .introFlat f))) (.one .introFlat f)) :=
  rightTriangle ha hb (.introFlat hf)

end

def unitAt (a : Expr) := mate a.power a (.bind .lam a.power (.var 0))
theorem unitTyped (ha : Judges (Γ.lock .flat) a (.univ i)) :
    Judges Γ (unitAt a) (a.fn (.one .repr a.power)) :=
  mateTyped ha.power ha (.lam ha.power .here)

theorem mate_sub (s : Sub) (a b f : Expr) :
    sub s (mate a b f) = mate (sub s a) (sub s b) (sub s f) := by
  simp only [mate, inverseTerm, chosen, sub]

theorem unit_sub (s : Sub) (a : Expr) : sub s (unitAt a) = unitAt (sub s a) := by
  simp only [unitAt, mate_sub, Expr.power, sub_fn, sub]; rfl

end RSTT.FlatParameters
