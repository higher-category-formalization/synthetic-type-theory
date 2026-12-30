import Foundation.RSTT.Extension
import Foundation.RSTT.Simplicial

/-!
# Extension types over simplicial shapes

Both arguments occur in the family for exchange. The endpoint equations
are checked on a variable, so neither can be obtained by β reduction.
-/
open RSTT RSTT.Ordinary RSTT.Simplicial

namespace Tests.Extensions

def base : Base theory.bare 0 := ⟨CubeCtx.empty, []⟩
def w : WFContext base .nil := .nil .nil

def segment : Shape interval := .full interval

def painted : Tm sig 1 1 :=
  .glue (le (.var 0) zero) (le zero (.var 0)) (.var 0) (.var 0)

def family : Ty sig 1 1 := .path .unit painted painted

def familyWF : IsType (base.over segment) (Ctx.nil.snoc .unit) family :=
  let v := w.rebase (.enter w.wf segment)
  let z := Derivation.snoc v (.unitF v)
  let u : Holds (base.over segment) (.disj (le (.var 0) zero) (le zero (.var 0))) :=
    ⟨z.wf, leTotal (.var 0) typedZero⟩
  let t := (Derivation.eta u (.var z 0)).regular.out.2.2
  .pathF (.unitF z) t t

def prescribed : Tm sig 1 0 := .lam (.refl painted)

def data : Exchange base .nil boundary₁ segment .unit family prescribed :=
  let v := w.rebase (.enter w.wf boundary₁)
  let j := Shape.Inclusion.toFull (T := theory) boundary₁
  let u := (familyWF.restrict w.wf j).openPath.2.1
  ⟨j, .unitF w, familyWF, .lam (.unitF v) (.introId u)⟩

example : JudgmentalIso base .nil
    (.ext boundary₁ segment (.pi .unit family) prescribed)
    (.pi .unit (.ext boundary₁ segment family (.app (prescribed.sub TSub.shift) (.var 0))))
    (.toPiMap segment) (.toExtMap segment) := data.iso

def L : Ty sig 0 0 := .extPi boundary₁ segment .unit family prescribed
def sectionCtx : Ctx sig 0 1 := Ctx.nil.snoc L

def sectionVar : HasType base sectionCtx (.var 0) (L.sub TSub.shift) :=
  .var (.snoc w data.left) 0

def leftFace : Holds base (boundary₁.atPoint zero) :=
  ⟨w.wf, .inl (.refl typedZero) (.eq typedZero typedOne)⟩

def rightFace : Holds base (boundary₁.atPoint one) :=
  ⟨w.wf, .inr (.eq typedZero typedOne) (.refl typedOne)⟩

def value (s : Point sig 0) : Tm sig 0 2 :=
  .glue (le s zero) (le zero s) (.var 0) (.var 0)

def atZero : TmEq base sectionCtx (.eval (.var 0) zero) (.lam (.refl (value zero)))
    (.pi .unit (.path .unit (value zero) (value zero))) :=
  .boundary sectionVar typedZero leftFace

def atOne : TmEq base sectionCtx (.eval (.var 0) one) (.lam (.refl (value one)))
    (.pi .unit (.path .unit (value one) (value one))) :=
  .boundary sectionVar typedOne rightFace

theorem different : value zero ≠ value one := by intro h; cases h

-- Replacing the neutral variable by a section tests ordinary substitution
-- into a boundary computation on an open function.
def fill : HasType base .nil (.extLam segment prescribed) L :=
  let u := Derivation.lam data.leftData.family.openPi.1 (.introId familyWF.openPath.2.1)
  data.leftData.intro u (.refl data.boundary)

example : TmEq base .nil (.eval (.extLam segment prescribed) zero)
    (prescribed.ps (.single zero)) ((Ty.pi .unit family).ps (.single zero)) :=
  atZero.replaceEq (.one w fill)

example : TmEq base .nil (.eval (.extLam segment prescribed) one)
    (prescribed.ps (.single one)) ((Ty.pi .unit family).ps (.single one)) :=
  .extBeta data.inclusion w data.leftData.family data.boundary
    (.lam data.leftData.family.openPi.1 (.introId familyWF.openPath.2.1))
    (.refl data.boundary) typedOne (includeMember data.inclusion typedOne rightFace)

-- A triangular extension relative to the inner horn, evaluated on its
-- bottom edge at a variable point.
def tri : Ty sig 0 0 := .ext horn₂₁ (simplex 2) .unit .unit

def triWF : IsType base .nil tri :=
  let v := w.rebase (.enter w.wf (simplex 2))
  let u := w.rebase (.enter w.wf horn₂₁)
  .extF (horn₂₁Same.forward.trans (hornInSimplex 2 1)) w (.unitF v) (.unit u)

example : TmEq (base.up interval) ((Ctx.nil.snoc .unit).snoc (.ext horn₂₁ (simplex 2) .unit .unit))
    (.eval (.var 0) Edges.bottom) .unit .unit :=
  let z := Derivation.snoc w (.unitF w)
  let d := Derivation.var (.snoc z (triWF.weaken z)) 0
  .boundary (d.weakenPoint interval) (.pair (.var 0) typedZero)
    ⟨(d.weakenPoint interval).regular.ctx.wf,
      .inr (.eq (.fst (.pair (.var 0) typedZero)) typedOne) (.betaSnd (.var 0) typedZero)⟩

/-!
Point comparison inside an extension, for arbitrary ambient faces.
The old point u has index 1 under t. Use the term f(u) in the family
and in the boundary, then specialize u and finally substitute for f.
-/
section
variable {n : Nat} {B : Base theory.bare n} {s t : Point sig n}

def functions (n : Nat) : Ctx sig n 1 :=
  Ctx.nil.snoc (.shapePi segment .unit)

def functionsWF (w : WF B.cube B.faces) : WFContext B (functions n) :=
  let ctx := Derivation.nil w (T := theory.bare) (B := B)
  .snoc ctx (emptyData ctx (.unitF (ctx.rebase (.enter w segment)))).form

def sectionAt (p : Point sig n) : Tm sig n 1 :=
  .extLam segment (.refl (.eval (.var 0) (p.subst .weaken)))

def familyAt (p : Point sig n) : Ty sig n 1 :=
  let x : Tm sig (n+1) 1 := .eval (.var 0) (p.subst .weaken)
  .ext boundary₁ segment (.path .unit x x) (.refl x)

def buildAt (w : WF B.cube B.faces) {p : Point sig n} (hp : Typed B.cube p interval) :
    HasType B (functions n) (sectionAt p) (familyAt p) :=
  let ctx := functionsWF (B := B) w
  let u := (Derivation.var ctx 0).extApp hp ⟨w, .truth⟩
  let v := u.rebase (.enter w segment)
  let h := u.rebase (.enter w boundary₁)
  .extIntro (.toFull boundary₁) ctx (.pathF (.unitF v.regular.ctx) v v)
    (.introId h) (.introId v) (.refl (.introId h))

def specialize (hs : Typed B.cube s interval) (ht : Typed B.cube t interval)
    (e : Holds B (.eq s t)) :
    TmEq B (functions n) (sectionAt s) (sectionAt t) (familyAt s) :=
  let v := BaseMap.weaken (B := B) e.context interval
  .point hs ht e (buildAt (B := B.up interval) v.wf (.var 0))

example (hs : Typed B.cube s interval) (ht : Typed B.cube t interval)
    (e : Holds B (.eq s t)) :
    HasType B (functions n) (sectionAt t) (familyAt s) :=
  (specialize hs ht e).regular.out.2.2

-- Substitute f on the left and its η-expansion on the right of (2.2).
-- The innermost point is bound by the new λ, while t is weakened only
-- by the outer binder. Both sides must still have the left fiber.
example (hs : Typed B.cube s interval) (ht : Typed B.cube t interval)
    (e : Holds B (.eq s t)) :
    TmEq B (functions n) (sectionAt s)
      (.extLam segment (.refl (.eval (.extLam segment (.eval (.var 0) (.var 0)))
        (t.subst .weaken)))) (familyAt s) :=
  let ctx := functionsWF (B := B) e.context
  let z : TypedSubst B .nil (functions n) (fun i => Fin.elim0 i) :=
    ⟨ctx, fun i => Fin.elim0 i⟩
  let h := (Related.refl z).snoc ctx.openCtx.2 (.extEta (.var ctx 0))
  (specialize hs ht e).tmEqCongr h

example (hs : Typed B.cube s interval) (ht : Typed B.cube t interval)
    (e : Holds B (.eq s t)) :
    TmEq B .nil
      (.extLam segment (.refl (.eval (.extLam segment .unit) (s.subst .weaken))))
      (.extLam segment (.refl (.eval (.extLam segment .unit) (t.subst .weaken))))
      ((familyAt s).sub (TSub.one (.extLam segment .unit))) :=
  let ctx := Derivation.nil (B := B) e.context
  let k := Derivation.shapeLam ctx (Derivation.unit (ctx.rebase (.enter e.context segment)))
  (specialize hs ht e).replaceEq (.one ctx k)

/- The argument of f now ranges over an arbitrary shape φ. Formation
of f(p) needs membership. It occurs under another shape binder in the
type of a later variable, the section and its result type. -/
variable {φ : Shape interval}

def functionsOn (φ : Shape interval) (n : Nat) : Ctx sig n 1 :=
  Ctx.nil.snoc (.shapePi φ .unit)

def buildOn {p : Point sig n} (hp : Typed B.cube p interval) (u : Holds B (φ.atPoint p)) :
    HasType B (functionsOn φ n) (sectionAt p) (familyAt p) :=
  let w := Derivation.nil (B := B) u.context
  let ctx := Derivation.snoc w (emptyData w (.unitF (w.rebase (.enter u.context φ)))).form
  let x := (Derivation.var ctx 0).extApp hp u
  let v := x.rebase (.enter u.context segment)
  let h := x.rebase (.enter u.context boundary₁)
  .extIntro (.toFull boundary₁) ctx (.pathF (.unitF v.regular.ctx) v v)
    (.introId h) (.introId v) (.refl (.introId h))

def genericOn (w : WF B.cube B.faces) (φ : Shape interval) :
    HasType (B.over φ) (functionsOn φ (n+1)) (sectionAt (.var 0)) (familyAt (.var 0)) :=
  buildOn (.var 0) (genericMember w φ)

example (hs : Typed B.cube s interval) (ht : Typed B.cube t interval)
    (u : Holds B (φ.atPoint s)) (v : Holds B (φ.atPoint t)) (e : Holds B (.eq s t)) :
    TyEq B (functionsOn φ n) (familyAt s) (familyAt t) :=
  (genericOn (B := B) e.context φ).regular.out.compareOn hs ht u v e

def specializeOn (hs : Typed B.cube s interval) (ht : Typed B.cube t interval)
    (u : Holds B (φ.atPoint s)) (v : Holds B (φ.atPoint t)) (e : Holds B (.eq s t)) :
    TmEq B ((functionsOn φ n).snoc (familyAt s))
      ((sectionAt s).sub TSub.shift) ((sectionAt t).sub TSub.shift) ((familyAt s).sub TSub.shift) :=
  let g := genericOn (B := B) e.context φ
  .pointOn hs ht u v e (g.weaken (.snoc g.regular.ctx g.regular.out))

example (hs : Typed B.cube s interval) (ht : Typed B.cube t interval)
    (u : Holds B (φ.atPoint s)) (v : Holds B (φ.atPoint t)) (e : Holds B (.eq s t)) :
    HasType B ((functionsOn φ n).snoc (familyAt s))
      ((sectionAt t).sub TSub.shift) ((familyAt s).sub TSub.shift) :=
  (specializeOn hs ht u v e).regular.out.2.2

end

end Tests.Extensions
