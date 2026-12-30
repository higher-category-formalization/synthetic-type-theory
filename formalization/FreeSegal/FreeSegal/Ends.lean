import OpenReedy.Basic
import Foundation.RSTT.Simplicial.Covariant.Transport

/-!
# Open lines and comparisons on their faces

A section over the line has a literal restriction over each vertex.
A term equality on that vertex identifies the restriction with a
specified element, even if the types were converted in the derivation.
-/
namespace RSTT.Simplicial.Split.FreeSegal.Transport
open Ordinary Transfer Transfer.Double Families Geometry Open Segal
open Descent Classifying
open Coordinates (family fiber sectionAt)
open Tagged (Elem)
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {L : Profile} {n m : Nat} {B : Base (language L) n} {Γ : Ctx sig n m}
  {X W : Double.{u}} {e : Env (stage B) m X}
  {A : Ty sig n m} {P : Ty sig n (m+1)} {Y : Ty sig (n+1) m}
  {x y f a : Tm sig n m} {z : Tm sig (n+1) m}
  {I : Cube sig} {J : Shape interval}
  {T : FamilyAt X} {K : FamilyAt (prod X (geo line))}
  (M : Open.Model.{u} L)

/-- Pull a family into an independent shape parameter. -/
theorem enter {F : Shape I} (h : WF B.cube B.faces) (v : Named (@M.table) e A T) :
    Named (@M.table) (e.over F) (A.ps .weaken) (T.pull (fst _ _)) := by
  have r : Move (varMode (@M.table)) e (e.over F) PSub.weaken Tm.var (fst _ _) :=
    ⟨⟨BaseMap.enter (B := stage B) h F,rfl⟩,fun i => ⟨i,rfl,rfl⟩⟩
  have p := v.action r
  rw [Ty.sub_id] at p
  exact p

theorem compare {A' : Ty sig n m} {v u : Elem X}
    (l : Legal (@M.table) Γ e) (p : TmEq B Γ x y A) (q : TyEq B Γ A A')
    (d : Named (@M.table) e A v.type) (c : Named (@M.table) e A' u.type)
    (s : Eval (@M.table) e x v) (r : Eval (@M.table) e y u) : v = u := by
  have h := p.regular.ctx.wf
  obtain ⟨_,i,j⟩ := (M.result q).2 l
  obtain ⟨z,b,k⟩ := Agrees.atName ((M.result p).2 l) h q.regular.out.1 i
  exact (s.agree b h (d.agree (i.atElem z) h q.regular.out.1) p.regular.out.2.1).trans
    (r.agree k h (c.agree (j.atElem z) h q.regular.out.2) p.regular.out.2.2).symm

abbrev faceMap (X : Double.{u}) (J : Shape interval) : Hom (prod X (geo J)) (prod X (geo line)) :=
  Families.base X (embed (⟨.truth⟩ : Shape.Inclusion theory J line))

/-- Equality of sections over the full vertex shape, before selecting
a point. This keeps the entire ordinary parameter diagram. -/
theorem atFace (l : Legal (@M.table) Γ e) (h : WF B.cube B.faces)
    {v : Elem (prod X (geo line))} {u : Elem X}
    (p : TmEq (B.over J) (Γ.ps .weaken) z (x.ps .weaken) Y)
    (q : TyEq (B.over J) (Γ.ps .weaken) Y (A.ps .weaken))
    (d : Named (@M.table) (e.over line) Y v.type) (c : Named (@M.table) e A u.type)
    (s : Eval (@M.table) (e.over line) z v) (r : Eval (@M.table) e x u) :
    v.pull (faceMap X J) = u.pull (fst _ _) := by
  let i : Shape.Inclusion theory J line := ⟨.truth⟩
  exact compare M (l.over h J) p q (Ext.restrictName h i _ d)
    (enter M h c) (Ext.restrict h i s) ((termMode (@M.table)).point h r J)

def close (J : Shape interval) (K : FamilyAt (prod X (geo line))) (s : K.Value) : Elem X :=
  ⟨.ext J line K.tag ⟨⟨.truth⟩⟩,curry s.map⟩

/-- Opening a read extension recovers a section in the supplied family.
Its transpose is exactly the element read at the extension. -/
theorem openLine {u : Tm sig (n+1) m} {v : Elem X}
    (p : HasType B Γ f (.ext J line Y u))
    (d : Named (@M.table) (e.over line) Y K)
    (n : Named (@M.table) e (.ext J line Y u) v.type)
    (r : Eval (@M.table) e f v) :
    ∃ s : K.Value, Eval (@M.table) (e.over line) f.openSection (K.elem s) ∧
      v = close J K s := by
  have h := p.regular.ctx.wf
  generalize q : v.type = Z at n
  cases n with
  | @ext _ _ _ _ _ _ _ _ _ _ R i b g y =>
    cases d.agree g (BaseMap.enter (B := B) h line).wf p.regular.out.openExt.family
    let u := v.asValue q
    have a : (Tagged.Ty.extension i K b).elem u = v := v.recover q
    rw [← a] at r ⊢
    exact ⟨_,Ext.openSection h i K b r,congrArg (Tagged.Elem.mk _) (curry_uncurry u.map).symm⟩

/-- Interpret a family pulled back along a generic line. The leg of the
pullback is the graph of the line section over its first projection. -/
abbrev along (Z : FamilyAt T.total) (s : (T.pull (fst X (geo line))).Value) :=
  Z.pull (Sec.extend (fst X (geo line)) s)

theorem alongName {Z : FamilyAt T.total} {s : (T.pull (fst X (geo line))).Value}
    (h : WF B.cube B.faces) (p : Named (@M.table) (e.extend T) P Z)
    (k : Eval (@M.table) (e.over line) z ((T.pull (fst X (geo line))).elem s)) :
    Named (@M.table) (e.over line) (through P z) (along Z s) := by
  have m : Reindexes (@M.table) (e.extend T) (e.over line) .weaken (.one z)
      (Sec.extend (fst X (geo line)) s) := by
    refine ⟨⟨BaseMap.enter (B := stage B) h line,rfl⟩,?_⟩
    intro j
    cases j using Fin.cases with
    | zero => exact k
    | succ i => exact Eval.var _ i
  exact p.action m

/-- Evaluate a line at a specified vertex while retaining the parameter. -/
def vertex (e : Env (stage B) m X) (J : Shape interval)
    {r : Point sig n} (d : Typed B.cube r interval) (p : Holds (stage B) (J.atPoint r)) :
    Hom X (prod X (geo line)) :=
  (faceMap X J).comp (Families.pair (.id _) (point e.pts d p))

theorem atVertex {v : Elem (prod X (geo line))} {u : Elem X}
    (q : v.pull (faceMap X J) = u.pull (fst _ _))
    {r : Point sig n} (d : Typed B.cube r interval) (p : Holds (stage B) (J.atPoint r)) :
    v.pull (vertex e J d p) = u :=
  congrArg (fun z => Tagged.Elem.pull z (Families.pair (.id _) (point e.pts d p))) q

end
end RSTT.Simplicial.Split.FreeSegal.Transport
