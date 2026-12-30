import Foundation

/-!
# RS 3.6–3.7 downstream checks

Retain a nonempty face context, a neutral triangular diagram and a
codomain depending on that diagram at the ambient point.
-/
open RSTT RSTT.Simplicial RSTT.Ordinary

namespace Tests.Section3

def base : Base theory.bare 0 := ⟨CubeCtx.empty, []⟩
def B := base.over (simplex 2)
def p : Point sig 1 := .var 0

def w : WFContext B .nil :=
  .nil (BaseMap.enter (B := base) .nil (simplex 2)).wf

def Γ : Ctx sig 1 1 := Ctx.nil.snoc (.diagram (simplex 2) .unit)
def u : HasType B Γ (.var 0) (.diagram (simplex 2) .unit) :=
  .var (.snoc w (Diagram.form (simplex 2) (.unitF w))) 0

def value : Tm sig 1 1 := .eval (.var 0) p
def fiber : Ty sig 1 1 := .path .unit value value

def c : IsType B Γ fiber :=
  let a := Diagram.eval u (.var 0) (genericMember (B := base) .nil (simplex 2))
  .pathF (.unitF u.regular.ctx) a a

open TriangleRetract in
example : TmEq (B.add (.conj (le p.fst p.snd) (le p.snd p.fst))) Γ
    (.eval (.var 0) (diag p)) value .unit :=
  (branches u (.var 0)).agree

open TriangleRetract in
example : TmEq B Γ (restrict (extend (.var 0))) (.var 0) (.diagram (simplex 2) .unit) :=
  restrictExtend u

open TriangleRetract in
example : TmEq B Γ (.compose (.lam (restrict (.var 0))) (.lam (extend (.var 0))))
    .identity (.arrow (.diagram (simplex 2) fiber) (.diagram (simplex 2) fiber)) :=
  (retract c).equation

-- The pointwise witness has the shape of the reflexivity field in sHoTT.
open TriangleRetract in
example :
    let D := Ty.diagram (simplex 2) fiber
    let i : Tm sig 1 1 := .lam (extend (.var 0))
    let r : Tm sig 1 1 := .lam (restrict (.var 0))
    HasType B Γ (.lam (.refl (.var 0)))
      (.pi D (.path (D.sub TSub.shift) (.app (r.sub TSub.shift) i.expand) (.var 0))) :=
  (retract c).homotopy

open PrismRetract in
example : JudgmentalRetract B Γ (.diagram (simplex 3) fiber)
    (.diagram ((simplex 2).product (simplex 1)) fiber)
    (.lam (extend (.var 0))) (.lam (restrict (.var 0))) :=
  retract c

end Tests.Section3
