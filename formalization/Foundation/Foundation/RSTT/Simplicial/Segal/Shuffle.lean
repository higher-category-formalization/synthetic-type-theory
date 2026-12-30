import Foundation.RSTT.Simplicial.Segal.Sweep
import Foundation.RSTT.Simplicial.PrismRetract

/-!
# The middle shuffle (RS 5.9)

Use the Segal witness on A in the context of the middle coordinate.
We only select one triangle at each parameter. No path between
functions and no extensionality assumption is needed.
-/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D : Ty sig n m} {x y z w f g h k a b c d : Tm sig n m} {σ : TSub sig n m l}
variable {s t r : Point sig n} {I : Cube sig} {K : Shape I}
variable {u v : Tm sig n m}

/-- Three composable edges with two specified composition triangles.
The two witnesses share their middle edge literally. -/
structure Triple (B : Base (Language.mk theory decls) n) (Γ : Ctx sig n m) (A : Ty sig n m)
    (x y z w f g h a b u v c : Tm sig n m) where
  first : TwoCell B Γ A x y z f g a u
  last : TwoCell B Γ A y z w g h b v
  segal : HasType B Γ c (isSegal A)

def prismCell (c f g h u v : Tm sig n m) (t : Point sig n) : Tm sig n m :=
  cell c (.eval f t) (.eval g t) (.eval h t) (sweep u t) (sweep v t)

/-- The point (s,t,r) is sent to ((s,r),t). -/
def middle (c f g h u v : Tm sig n m) (s t r : Point sig n) : Tm sig n m :=
  .eval (prismCell c f g h u v t) (.pair s r)

theorem middle_ps (c f g h u v : Tm sig n m) (s t r : Point sig n) (ρ : PSub sig n l) :
    (middle c f g h u v s t r).ps ρ =
    middle (c.ps ρ) (f.ps ρ) (g.ps ρ) (h.ps ρ) (u.ps ρ) (v.ps ρ)
      (s.subst ρ) (t.subst ρ) (r.subst ρ) := by
  simp only [middle, prismCell, cell, chosen, Tm.ps, sweep_ps]
  rfl

def tetra (c f g h u v : Tm sig n m) : Tm sig n m :=
  let p : Point sig (n+1) := .var 0
  .extLam (simplex 3) (middle (c.ps .weaken) (f.ps .weaken) (g.ps .weaken)
    (h.ps .weaken) (u.ps .weaken) (v.ps .weaken) p.fst.fst p.fst.snd p.snd)

namespace Triple
variable (d : Triple B Γ A x y z w f g h a b u v c)
include d

def enter (K : Shape I) : Triple (B.over K) (Γ.ps .weaken) (A.ps .weaken)
    (x.ps .weaken) (y.ps .weaken) (z.ps .weaken) (w.ps .weaken) (f.ps .weaken)
    (g.ps .weaken) (h.ps .weaken) (a.ps .weaken) (b.ps .weaken) (u.ps .weaken)
    (v.ps .weaken) (c.ps .weaken) :=
  ⟨d.first.enter K, d.last.enter K, by
    rw [← isSegal_ps]
    exact d.segal.rebase (.enter d.segal.regular.ctx.wf K)⟩

def slice (ht : Typed B.cube t interval) :
    TwoCell B Γ A (.eval f t) (.eval g t) (.eval h t) (sweep u t) (sweep v t)
      (comp c (.eval f t) (.eval g t) (.eval h t) (sweep u t) (sweep v t))
      (prismCell c f g h u v t) :=
  chosenCell d.segal (d.first.sweepEdge ht) (d.last.sweepEdge ht)

def value (ht : Typed B.cube t interval) (rs : Deriv theory B.cube B.faces (le r s)) :
    HasType B Γ (middle c f g h u v s t r) A :=
  (d.slice ht).value rs

def low (ts : Deriv theory B.cube B.faces (le t s)) (hr : Typed B.cube r interval)
    (e : Deriv theory B.cube B.faces (.eq r zero)) :
    TmEq B Γ (middle c f g h u v s t r) (.eval u (.pair s t)) A :=
  let ht := (leSides ts.form).1
  let hs := (leSides ts.form).2
  ((d.slice ht).bottom hs hr e).trans ((d.first.sweepBeta hs ht).trans
    ((d.first.pieces hs ht).betaL ⟨d.segal.regular.ctx.wf, ts⟩))

def high (hs : Typed B.cube s interval) (rt : Deriv theory B.cube B.faces (le r t))
    (e : Deriv theory B.cube B.faces (.eq s one)) :
    TmEq B Γ (middle c f g h u v s t r) (.eval v (.pair t r)) A :=
  let hr := (leSides rt.form).1
  let ht := (leSides rt.form).2
  ((d.slice ht).right hs hr e).trans ((d.last.sweepBeta hr ht).trans
    ((d.last.pieces hr ht).betaR ⟨d.segal.regular.ctx.wf, rt⟩))

def tetraTyped : HasType B Γ (tetra c f g h u v) (.diagram (simplex 3) A) := by
  let l := d.segal.regular.ctx
  let i := genericMember (B := B) l.wf (simplex 3)
  exact .shapeLam l ((d.enter (simplex 3)).value (.snd (.fst (.var 0)))
    (leTrans i.proof.left i.proof.right))


/-- Equality of the parameter may hold only on the face under study. -/
def compareParameter {t' : Point sig n} (ht : Typed B.cube t interval)
    (ht' : Typed B.cube t' interval) (rs : Deriv theory B.cube B.faces (le r s))
    (e : Deriv theory B.cube B.faces (.eq t t')) :
    TmEq B Γ (middle c f g h u v s t r) (middle c f g h u v s t' r) A := by
  let w := d.segal.regular.ctx.wf
  let j := BaseMap.enter (B := B) w line
  have i : Holds (B.over line) (le (r.subst .weaken) (s.subst .weaken)) := j.holds ⟨w, rs⟩
  let p := (d.enter line).value (t := .var 0) (.var 0) i.proof
  have a := Derivation.pointOn (ψ := line) ht ht' ⟨w, .truth⟩ ⟨w, .truth⟩ ⟨w, e⟩ p
  simp only [middle_ps, Point.subst_comp, Tm.ps_comp, Ty.ps_comp, Ctx.ps_comp,
    PSub.weaken_single, Ctx.ps_id, Tm.ps_id, Ty.ps_id, Point.subst_id] at a
  exact a

def compareEnds {s' r' : Point sig n} (ht : Typed B.cube t interval)
    (rs : Deriv theory B.cube B.faces (le r s))
    (rs' : Deriv theory B.cube B.faces (le r' s'))
    (es : Deriv theory B.cube B.faces (.eq s s')) (er : Deriv theory B.cube B.faces (.eq r r')) :
    TmEq B Γ (middle c f g h u v s t r) (middle c f g h u v s' t r') A := by
  let w := d.segal.regular.ctx.wf
  let a := leSides rs.form
  let b := leSides rs'.form
  have e := (d.slice ht).triangle.evalPointEq (.pair a.2 a.1) (.pair b.2 b.1)
    (triangleMember (B := B) w rs) (triangleMember (B := B) w rs')
    ⟨w, .pairCongr a.2 a.1 es er⟩
  rw [Ty.ps_comp, PSub.weaken_single, Ty.ps_id] at e
  exact e

/-- Computation on every ordered triple, including all degeneracies. -/
def tetraBeta (rt : Deriv theory B.cube B.faces (le r t))
    (ts : Deriv theory B.cube B.faces (le t s)) :
    TmEq B Γ (.eval (tetra c f g h u v) (PrismRetract.triple s t r))
      (middle c f g h u v s t r) A := by
  let w := d.segal.regular.ctx
  let hs := (leSides ts.form).2
  let ht := (leSides ts.form).1
  let hr := (leSides rt.form).1
  let hp := Typed.pair (.pair hs ht) hr
  let p := PrismRetract.member (B := B) w.wf rt ts
  let q := PrismRetract.coordinates (B := B) hs ht hr
  let i := (genericMember (B := B) w.wf (simplex 3)).proof
  let b := (d.enter (simplex 3)).value (.snd (.fst (.var 0))) (leTrans i.left i.right)
  let j := emptyData w b.regular.out
  have a := Derivation.extBeta j.inclusion w j.family j.boundary b
    (.abortEq (genericMember w.wf (.empty _) (B := B)) (b.restrict w.wf j.inclusion)) hp p
  rw [middle_ps] at a
  simp only [Tm.ps_comp, Ty.ps_comp, PSub.weaken_single, Ty.ps_id, Tm.ps_id] at a
  let l := d.compareEnds hp.fst.snd (leTrans p.proof.left p.proof.right)
    (leTrans rt ts) q.first q.third
  exact a.trans (l.trans (d.compareParameter hp.fst.snd ht (leTrans rt ts) q.second))

end Triple
end RSTT.Simplicial.Segal
