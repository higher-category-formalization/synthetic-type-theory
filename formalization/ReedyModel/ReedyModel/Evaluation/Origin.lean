import ReedyModel.Evaluation.AtStage

/-!
# Reading the two binders of based induction

Use the display and the map of the center to present its carrier.
In this presentation the name is the composite of those two maps.
The path space then agrees definitionally with the domain of the
split curried eliminator.
-/
namespace RSTT.Simplicial.Split.Geometry.Graph
open Ordinary Descent Classifying Transfer Transfer.Double Families
noncomputable section
universe u
variable {R : Evaluation.{u}} (h : Graph R)
  {n m : Nat} {B : Base theory.bare n} {Γ : Ctx sig n m}
  {X : Double.{u}} {e : Assignment B m X}
  {A : Ty sig n m} {a : Tm sig n m} {v : Element admissible X}

abbrev spoke (v : Element admissible X) : TypeOver v.type.total :=
  TypeOver.identity (v.type.pull v.type.projection)
    (Sec.pull (⟨v.point,rfl⟩ : v.type.Value) v.type.projection) (Sec.var _ _)

abbrev around (e : Assignment B m X) (v : Element admissible X) :
    Assignment B (m+2) ((paths v.d).doubleCtx v.point) :=
  (e.extend v.type).extend (spoke v)

abbrev jResult (v : Element admissible X) (C : TypeOver (spoke v).total) :=
  TypeOver.pi v.type (TypeOver.pi (spoke v) C)

abbrev zeroPath (v : Element admissible X) : Element admissible X :=
  ⟨(spoke v).d,(paths v.d).r.comp v.point⟩

structure Identity (R : Evaluation.{u}) : Prop where
  refl : ∀ {n m} {B : Base theory.bare n} {X : Double.{u}} {e : Assignment B m X}
    {a v}, Reads R e a v → Reads R e (.refl a) (zeroPath v)
  elim : ∀ {n m} {B : Base theory.bare n} {X : Double.{u}} {e : Assignment B m X}
    {A a P d} {v : Element admissible X} {C : TypeOver (spoke v).total} {s},
    Named R e A v.type → Reads R e a v → Named R (around e v) P C →
    R e d (C.pull ((paths v.d).origin v.point)) s →
    R e (.j (.jType A a P) d) (jResult v C)
      (Paths.curried (a := v.point) (C := C.name) (basedJ v.d C.d) s)

def plug (a : Tm sig n m) : TSub sig n (m+2) m :=
  .comp (.lift (.one a)) (.one (.refl a))

theorem middle (a : Tm sig n m) : plug a 1 = a := by
  change (a.ren Fin.succ).sub (.one (.refl a)) = a
  rw [Tm.ren_sub]
  exact Tm.sub_id _

theorem twice (a f : Tm sig n m) :
    f.expand.expand.sub (plug a) = .app (.app f a) (.refl a) := by
  have u : TSub.comp (TSub.comp (TSub.shift : TSub sig n m (m+1)) .shift) (plug a) = Tm.var :=
    rfl
  simp only [Tm.expand,Tm.sub,Tm.sub_comp,u,Tm.sub_id]
  exact congrArg (fun y => Tm.app (.app f y) (.refl a)) (middle a)

include h

theorem spokeName (w : WF B.cube B.faces) (t : Named R e A v.type) (r : Reads R e a v) :
    Named R (e.extend v.type) (.path (A.sub TSub.shift) (a.sub TSub.shift) (.var 0))
      (spoke v) := by
  have k := t.substitute h.toWeakening h.sub (h.drop w v.type)
  have j := h.sub (h.drop w v.type) r
  rw [Ty.ps_id] at k
  rw [Tm.ps_id] at j
  have z := h.var (e.extend v.type) 0
  have l : (e.extend v.type).vars 0 = v.type.newest := rfl
  rw [l] at z
  have b : v.type.newest.type = v.type.pull v.type.projection := Split.model.tp_q _
  have m : R (e.extend v.type) (.var 0) (v.type.pull v.type.projection)
      (v.type.newest.asValue b) :=
    (show ∀ {T} (q : v.type.newest.type = T), R (e.extend v.type)
      (.var 0) T (v.type.newest.asValue q) from fun q => by cases q; exact z) b
  have y : v.type.newest.asValue b = Sec.var v.d.p v.type.name :=
    Sec.ext (eq_of_heq (Element.mk.inj (v.type.newest.recover b)).2)
  rw [y] at m
  exact .path k j m

theorem origin (p : Identity R) (w : WF B.cube B.faces) (r : Reads R e a v) :
    Move R (around e v) e Point.var (plug a) ((paths v.d).origin v.point) := by
  refine ⟨⟨.id w,rfl⟩,?_⟩
  intro i
  cases i using Fin.cases with
  | zero => exact p.refl r
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      have g : ((around e v).vars 1).pull ((paths v.d).origin v.point) = v :=
        congrArg (Element.mk v.d) (congrArg (fun f => Hom.comp f v.point) (paths v.d).tgt)
      change Reads R e (plug a 1) (((around e v).vars 1).pull _)
      rw [middle,g]
      exact r
    | succ i => exact h.var e i

end
end RSTT.Simplicial.Split.Geometry.Graph
