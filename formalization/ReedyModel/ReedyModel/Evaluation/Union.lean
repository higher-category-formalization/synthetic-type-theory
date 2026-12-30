import ReedyModel.Evaluation.Preservation
/-!
# Introducing a term over a union

The two semantic terms need only exist on their own guards. At the
overlap the partial equality principle suffices to construct their
common restriction and hence the geometric gluing.
-/
namespace RSTT.Simplicial.Split.Geometry
open Ordinary Descent Transfer Transfer.Double Families
noncomputable section
universe u
variable {R : Evaluation.{u}} {n m : Nat} {B : Base theory.bare n}
  {Γ : Ctx sig n m} {X : Double.{u}} {e : Assignment B m X}
  {p q : Tope sig n} {A : Ty sig n m} {T : TypeOver X}

def Forms (R : Evaluation.{u}) (B : Base theory.bare n) (Γ : Ctx sig n m) (A : Ty sig n m) :=
  ∀ {X : Double.{u}} {e : Assignment B m X}, Legal R Γ e → ∃ T, Named R e A T

def ReadsAt (R : Evaluation.{u}) (B : Base theory.bare n) (Γ : Ctx sig n m)
    (x : Tm sig n m) (A : Ty sig n m) :=
  ∀ {X : Double.{u}} {e : Assignment B m X}, Legal R Γ e →
    ∃ T, Named R e A T ∧ ∃ s, R e x T s

namespace Consistent
variable (h : Consistent R)
include h

theorem atName {x} (r : ReadsAt R B Γ x A) (l : Legal R Γ e) (t : Named R e A T) :
    ∃ s, R e x T s := by
  obtain ⟨_,a,b⟩ := r l
  cases Named.unique h.unique a t
  exact b

theorem faceMove (w : WF B.cube B.faces) (f : Form B.cube p) :
    Move R e (e.faceAt p) Point.var Tm.var (inc e.pts p) := by
  refine ⟨⟨⟨.id _,w.cons f,?_⟩,rfl⟩,fun i => h.var _ i⟩
  intro z i
  rw [Tope.subst_id]
  exact bySlot (w.cons f) (.there i)

theorem onFace (w : WF B.cube B.faces) (f : Form B.cube p) (d : Named R e A T) :
    Named R (e.faceAt p) A (T.pull (inc e.pts p)) := by
  have u := d.substitute h.toWeakening h.sub (h.faceMove w f)
  rw [Ty.ps_id,Ty.sub_id] at u
  exact u

theorem legalFace (w : WF B.cube B.faces) (f : Form B.cube p) (d : Legal R Γ e) :
    Legal R Γ (e.faceAt p) := fun i => h.onFace w f (d i)

omit h in
def select (e : Assignment B m X) (v : ∀ {i j} (z : X.level i j),
    HoldsAt e.pts q z → HoldsAt e.pts p z) : Hom (face e.pts q) (face e.pts p) :=
  ⟨fun z => ⟨z.val,v _ z.property⟩,fun _ _ _ => rfl⟩

theorem branch {x s} (a : Holds (B.add q) p)
    (v : ∀ {i j} (z : X.level i j), HoldsAt e.pts q z → HoldsAt e.pts p z)
    (u : R (e.faceAt p) x (T.pull (inc e.pts p)) s) :
    R (e.faceAt q) x (T.pull (inc e.pts q)) (s.pull (select e v)) := by
  have k : Move R (e.faceAt p) (e.faceAt q) Point.var Tm.var (select e v) := by
    refine ⟨⟨⟨.id _,a.context,?_⟩,rfl⟩,fun i => h.var _ i⟩
    intro z i
    rw [Tope.subst_id]
    cases i with
    | here => exact a
    | there i => exact bySlot a.context (.there i)
  have t := h.sub k u
  rw [Tm.ps_id,Tm.sub_id] at t
  exact t

theorem paste {x y} (d : Holds B (.disj p q)) (c : Forms R B Γ A)
    (s : ReadsAt R (B.add p) Γ x A) (t : ReadsAt R (B.add q) Γ y A)
    (a : TmEq (B.add (.conj p q)) Γ x y A) : ReadsAt R B Γ (.glue p q x y) A := by
  intro X e l
  obtain ⟨T,z⟩ := c l
  obtain ⟨u,j⟩ := h.atName s (h.legalFace d.context (leftForm d) l)
    (h.onFace d.context (leftForm d) z)
  obtain ⟨v,k⟩ := h.atName t (h.legalFace d.context (rightForm d) l)
    (h.onFace d.context (rightForm d) z)
  have wf := d.context.cons (overlapForm (B := B) d)
  have left : Holds (B.add (.conj p q)) p := ⟨wf,.left (.hyp .here (overlapForm (B := B) d))⟩
  have right : Holds (B.add (.conj p q)) q := ⟨wf,.right (.hyp .here (overlapForm (B := B) d))⟩
  have g := h.preserve (h.legalFace d.context (overlapForm (B := B) d) l) a
    (h.onFace d.context (overlapForm (B := B) d) z) (h.branch left (fun _ h => h.1) j)
  have r := h.unique (z.presented.pull _) g (h.branch right (fun _ h => h.2) k)
  let w : Branches e.pts p q T.d.p T.name :=
    ⟨d,u,v,fun x l r' => Hom.at (congrArg Sec.map r) ⟨x,l,r'⟩⟩
  exact ⟨_,z,_,h.glue w j k⟩

end Consistent
end
end RSTT.Simplicial.Split.Geometry
