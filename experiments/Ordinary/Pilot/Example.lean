import Pilot.Figure

/-!
End-to-end test. The point occurrences come from Figure 3 and the
interval laws. No extra type family, term symbol or conversion table.
-/
open RSTT RSTT.Simplicial
namespace Pilot.Example

variable {n m : Nat} {B : Base n} {Γ : Ctx n m} {p : Point sig n}
  {A : Ty n m} {a : Tm n m}

/-- An explicit cover whose two faces coalesce at 0. -/
def paint (p : Point sig n) (a : Tm n m) : Tm n m :=
  .glue (le p zero) (le zero p) a a

theorem cover (h : WF B.cube B.faces) (hp : Typed B.cube p interval) :
    Holds B (.disj (le p zero) (le zero p)) :=
  ⟨⟨h, leTotal hp typedZero⟩⟩

def painted (hp : Typed B.cube p interval) (w : D B Γ .ctx)
    (f : D B Γ (.ty A)) (x : D B Γ (.tm a A)) : D B Γ (.tm (paint p a) A) :=
  let u := cover (B := B) w.wf hp
  .glue u f (x.addHyp w (leftForm u)) (x.addHyp w (rightForm u))
    (.refl (x.addHyp w (overlapForm u)))

def F (p : Point sig n) : Ty n m := .path .unit (paint p .unit) .unit
def G (p : Point sig n) (x : Tm n m) : Ty n m := .path (F p) x x
def H (p : Point sig n) (x y : Tm n m) : Ty n m := .path (G p x) y y
def K (p : Point sig n) (x y z : Tm n m) : Ty n m := .path (H p x y) z z

def formed (hp : Typed B.cube p interval) (w : D B Γ .ctx) : D B Γ (.ty (F p)) :=
  .pathF (.unitF w) (painted hp w (.unitF w) (.unit w)) (.unit w)

def X (p : Point sig n) : Ctx n 3 :=
  (((Ctx.nil.snoc (F p)).snoc (G p (.var 0))).snoc (H p (.var 1) (.var 0)))

def wfX (h : WF B.cube B.faces) (hp : Typed B.cube p interval) : D B (X p) .ctx :=
  let x := D.snoc (.nil h) (formed (B := B) hp (.nil h))
  let y := D.snoc x (.pathF (x.lookup 0) (.var x 0) (.var x 0))
  .snoc y (.pathF (y.lookup 0) (.var y 0) (.var y 0))

def s : Point sig 2 := .var 0
def t : Point sig 2 := .var 1
def u : Point sig 3 := .var 0
def base : Base 2 := ⟨intervalCtx 2, [le s t, le t s]⟩

theorem hs : Typed base.cube s interval := typedVar 0
theorem ht : Typed base.cube t interval := typedVar 1
theorem hu : Typed (base.up interval).cube u interval := Typed.var 0
theorem valid : WF base.cube base.faces :=
  (WF.nil.cons (leForm ht hs)).cons (leForm hs ht)

theorem same : Holds base (.eq s t) :=
  ⟨⟨valid, leAntisymm (.hyp .here (leForm hs ht)) (.hyp (.there .here) (leForm ht hs))⟩⟩

def R (p : Point sig n) : Ty n 3 := K p (.var 2) (.var 1) (.var 0)
def body (p : Point sig n) : Tm n 3 := paint p (.refl (.var 0))

def generic : D (base.up interval) (X u) (.tm (body u) (R u)) :=
  let w := wfX (B := base.up interval) (MapB.weaken valid interval (B := base)).wf hu
  painted hu w (.pathF (w.lookup 0) (.var w 0) (.var w 0)) (.introId (.var w 0))

def compare : CtxEq base (X s) (X t) :=
  generic.regular.ctx.compareCtx hs ht same

def specialized : D base (X s) (.eq (body s) (body t) (R s)) :=
  D.point hs ht same generic

def rhs : D base (X s) (.tm (body t) (R s)) :=
  specialized.regular.out.2.2

/-- Check that neither the context nor the terms agree as raw syntax. -/
theorem different : X s ≠ X t ∧ body s ≠ body t ∧ R s ≠ R t := by
  constructor
  · intro h; cases h
  constructor <;> intro h <;> cases h

end Pilot.Example
