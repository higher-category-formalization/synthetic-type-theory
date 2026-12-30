import Foundation.RSTT.Ordinary
import Foundation.RSTT.Simplicial

open RSTT RSTT.Simplicial RSTT.Ordinary

namespace Tests.Ordinary.Interval

/-!
End-to-end test. The point occurrences come from Figure 3 and the
interval laws. No extra type family, term symbol or conversion table.
-/

variable {n m : Nat} {B : Base theory.bare n} {Γ : Ctx sig n m} {p : Point sig n}
  {A : Ty sig n m} {a : Tm sig n m}

/-- An explicit cover whose two faces coalesce at 0. -/
def paint (p : Point sig n) (a : Tm sig n m) : Tm sig n m :=
  .glue (le p zero) (le zero p) a a

def cover (h : WF B.cube B.faces) (hp : Typed B.cube p interval) :
    Holds B (.disj (le p zero) (le zero p)) :=
  ⟨h, leTotal hp typedZero⟩

def painted (hp : Typed B.cube p interval) (w : Derivation B Γ .ctx)
    (f : Derivation B Γ (.ty A)) (x : Derivation B Γ (.tm a A)) : Derivation B Γ (.tm (paint p a) A) :=
  let u := cover (B := B) w.wf hp
  .glue u f (x.addHyp w (leftForm u)) (x.addHyp w (rightForm u))
    (.refl (x.addHyp w (overlapForm u)))

def F (p : Point sig n) : Ty sig n m := .path .unit (paint p .unit) .unit
def G (p : Point sig n) (x : Tm sig n m) : Ty sig n m := .path (F p) x x
def H (p : Point sig n) (x y : Tm sig n m) : Ty sig n m := .path (G p x) y y
def K (p : Point sig n) (x y z : Tm sig n m) : Ty sig n m := .path (H p x y) z z

def formed (hp : Typed B.cube p interval) (w : Derivation B Γ .ctx) : Derivation B Γ (.ty (F p)) :=
  .pathF (.unitF w) (painted hp w (.unitF w) (.unit w)) (.unit w)

def X (p : Point sig n) : Ctx sig n 3 :=
  (((Ctx.nil.snoc (F p)).snoc (G p (.var 0))).snoc (H p (.var 1) (.var 0)))

def wfX (h : WF B.cube B.faces) (hp : Typed B.cube p interval) : Derivation B (X p) .ctx :=
  let x := Derivation.snoc (.nil h) (formed (B := B) hp (.nil h))
  let y := Derivation.snoc x (.pathF (x.lookup 0) (.var x 0) (.var x 0))
  .snoc y (.pathF (y.lookup 0) (.var y 0) (.var y 0))

def s : Point sig 2 := .var 0
def t : Point sig 2 := .var 1
def u : Point sig 3 := .var 0
def base : Base theory.bare 2 := ⟨intervalCtx 2, [le s t, le t s]⟩

theorem hs : Typed base.cube s interval := typedVar 0
theorem ht : Typed base.cube t interval := typedVar 1
theorem hu : Typed (base.up interval).cube u interval := Typed.var 0
theorem valid : WF base.cube base.faces :=
  (WF.nil.cons (leForm ht hs)).cons (leForm hs ht)

def same : Holds base (.eq s t) :=
  ⟨valid, leAntisymm (.hyp .here (leForm hs ht)) (.hyp (.there .here) (leForm ht hs))⟩

def R (p : Point sig n) : Ty sig n 3 := K p (.var 2) (.var 1) (.var 0)
def body (p : Point sig n) : Tm sig n 3 := paint p (.refl (.var 0))

def generic : Derivation (base.up interval) (X u) (.tm (body u) (R u)) :=
  let w := wfX (B := base.up interval) (BaseMap.weaken valid interval (B := base)).wf hu
  painted hu w (.pathF (w.lookup 0) (.var w 0) (.var w 0)) (.introId (.var w 0))

def compare : CtxEq base (X s) (X t) :=
  generic.regular.ctx.compareCtx hs ht same

def specialized : Derivation base (X s) (.eq (body s) (body t) (R s)) :=
  Derivation.point hs ht same generic

def rhs : Derivation base (X s) (.tm (body t) (R s)) :=
  specialized.regular.out.2.2

/-- Check that neither the context nor the terms agree as raw syntax. -/
theorem different : X s ≠ X t ∧ body s ≠ body t ∧ R s ≠ R t := by
  constructor
  · intro h; cases h
  constructor <;> intro h <;> cases h

/-!
Substitute through two dependent declarations and through a gluing
whose overlap is an instance of (2.2). Every expected endpoint and
type below is written out independently of the substitution operation.
-/

def Θ : Ctx sig 2 1 := Ctx.nil.snoc (F s)
def target : Derivation base Θ .ctx := .snoc (.nil valid) (formed hs (.nil valid))

def tag : Tm sig 2 1 := paint s (.var 0)
def tagged : Derivation base Θ (.tm tag (F s)) :=
  painted hs target (target.lookup 0) (.var target 0)

def tuple : TSub sig 2 3 1 :=
  Fin.cases (.refl (.refl tag)) (Fin.cases (.refl tag) (fun _ => tag))

def assigned : TypedSubst base (X s) Θ tuple where
  target := target
  vars i := by
    cases i using Fin.cases with
    | zero => exact .introId (.introId tagged)
    | succ i =>
      cases i using Fin.cases with
      | zero => exact .introId tagged
      | succ i =>
        cases i using Fin.cases with
        | zero => exact tagged
        | succ j => exact Fin.elim0 j

/-- Stop after the first use of (*) to inspect the two changed declarations. -/
def partialCtx : Ctx sig 2 3 :=
  (Θ.snoc (G s tag)).snoc (H s (paint s (.var 1)) (.var 0))

def partialTy : Ty sig 2 3 := K s (paint s (.var 2)) (.var 1) (.var 0)

def firstStep : Derivation base partialCtx (.eq (body s) (body t) partialTy) :=
  let tail := Over.snoc (Over.snoc
    (Over.nil (Γ := Θ.snoc (F s)) (Θ := Θ) (σ := TSub.one tag))
    (G s (.var 0))) (H s (.var 1) (.var 0))
  Derivation.star tagged tail (specialized.prepend target)

def partialWF : Derivation base partialCtx .ctx := firstStep.regular.ctx
theorem changed : partialCtx ≠ X s ∧ partialTy ≠ R s := by
  constructor <;> intro h <;> cases h

def result : Ty sig 2 1 := K s tag (.refl tag) (.refl (.refl tag))
def output (p : Point sig 2) : Tm sig 2 1 := paint p (.refl (.refl (.refl tag)))

def simultaneous : Derivation base Θ (.eq (output s) (output t) result) :=
  specialized.replaceEq assigned

def checkedRhs : Derivation base Θ (.tm (output t) result) :=
  simultaneous.regular.out.2.2

/-- The two branches differ. The overlap proof uses point equality. -/
def joined : Derivation base (X s)
    (.tm (.glue (le s zero) (le zero s) (body s) (body t)) (R s)) :=
  let h := cover (B := base) valid hs
  let r := specialized.regular
  .glue h r.out.1 (r.out.2.1.addHyp r.ctx (leftForm h))
    (r.out.2.2.addHyp r.ctx (rightForm h)) (specialized.addHyp r.ctx (overlapForm h))

def substitutedGlue : Derivation base Θ
    (.tm (.glue (le s zero) (le zero s) (output s) (output t)) result) :=
  joined.replace assigned

/-- Now substitute into an equality whose tree already contains (*). -/
def again : Derivation base Θ (.eq (output s) (output t) result) :=
  simultaneous.replaceEq (.id target)

/-- Replace x and y while retaining z with its reindexed declaration. -/
def underZ : Derivation base (Θ.snoc (H s tag (.refl tag)))
    (.eq (paint s (.refl (.var 0))) (paint t (.refl (.var 0)))
      (K s (paint s (.var 1)) (.refl (paint s (.var 1))) (.var 0))) := by
  let xy := (Ctx.nil.snoc (F s)).snoc (G s (.var 0))
  let h := TypedSubst.tail (Γ := xy) (A := H s (.var 1) (.var 0)) assigned
  exact h.eqOver (.snoc .nil (H s (.var 1) (.var 0))) specialized

example : HasType base (X t) (body s) (R t) :=
  .conv (specialized.regular.out.2.1.changeCtx compare.symm.fit)
    ((generic.regular.out.compareTy hs ht same).changeCtx compare.symm.fit)

/-!
The same glued term after two point substitutions. At zero the faces
coincide. At one the left branch is contradictory. Also use branch
computation and local equality to convert an identity proof.
-/

def origin : Base theory.bare 0 := ⟨intervalCtx 0, []⟩

def collapse (p : Point sig 0) (h : Typed origin.cube p interval) :
    BaseMap base origin (fun _ => p) := by
  refine ⟨fun _ => h, WF.nil, ?_⟩
  intro r i
  cases i with
  | here => exact ⟨WF.nil, leRefl h⟩
  | there j =>
    cases j with
    | here => exact ⟨WF.nil, leRefl h⟩
    | there k => nomatch k

def coincident : Derivation origin (Θ.ps (fun _ => zero))
    (.tm (.glue (le zero zero) (le zero zero) ((output s).ps (fun _ => zero))
      ((output t).ps (fun _ => zero))) (result.ps (fun _ => zero))) :=
  substitutedGlue.rebase (collapse zero typedZero)

def atOne : Derivation origin (Θ.ps (fun _ => one))
    (.tm (.glue (le one zero) (le zero one) ((output s).ps (fun _ => one))
      ((output t).ps (fun _ => one))) (result.ps (fun _ => one))) :=
  substitutedGlue.rebase (collapse one typedOne)

/-- Compute the zero specialization directly by a composite assignment.
The ordinary images themselves contain point-dependent gluing terms. -/
example : Derivation origin (Θ.ps (fun _ => zero))
    (.tm (.glue (le zero zero) (le zero zero) ((output s).ps (fun _ => zero))
      ((output t).ps (fun _ => zero))) (result.ps (fun _ => zero))) := by
  have f : Subst.Typed base (X s) base Θ ⟨Point.var, tuple⟩ := by
    refine ⟨.id valid, ?_⟩
    simp only [Ctx.ps_id]
    exact assigned
  let g : Subst.Typed base Θ origin (Θ.ps fun _ => zero) ⟨fun _ => zero, Tm.var⟩ :=
    ⟨collapse zero typedZero, .id (target.rebase (collapse zero typedZero))⟩
  exact joined.reindex (f.comp g)

def impossible : Holds (origin.add (le one zero)) .bot :=
  let f := leForm (Ξ := origin.cube) typedOne typedZero
  ⟨WF.nil.cons f, distinct (leAntisymm (lower typedOne) (.hyp .here f))⟩

def deadBranch : Derivation (origin.add (le one zero)) (Θ.ps (fun _ => one))
    (.eq ((output s).ps (fun _ => one)) .abort (result.ps (fun _ => one))) :=
  .abortEq impossible ((simultaneous.rebase (collapse one typedOne)).regular.out.2.1.addHyp
    atOne.regular.ctx (leForm typedOne typedZero))

def localUnit : Derivation base Θ (.eq (paint s .unit) .unit .unit) :=
  let u := cover (B := base) valid hs
  let x := Derivation.unit (target.weaker (leftForm u))
  let y := Derivation.unit (target.weaker (rightForm u))
  let e := Derivation.refl (Derivation.unit (target.weaker (overlapForm u)))
  let c := Derivation.unitF target
  Derivation.localEq u (.glue u c x y e) (.unit target)
    (Derivation.displayedLeft u c x y e) (Derivation.displayedRight u c x y e)

def converted : Derivation base Θ (.tm (.refl .unit) (F s)) :=
  .conv (.introId (.unit target)) (.pathEq (.tyRefl (.unitF target))
    (.sym localUnit) (.refl (.unit target)))

end Tests.Ordinary.Interval
