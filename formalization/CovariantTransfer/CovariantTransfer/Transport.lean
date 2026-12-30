import CovariantTransfer.Assume
import FreeSegal.Reindex

/-! The edge, chosen lift and endpoint term over an arbitrary semantic environment. -/
namespace RSTT.Simplicial.Split.External
open Ordinary Transfer Transfer.Double Families Geometry Open Segal
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

open FreeSegal.Transport
namespace Sections
variable {L : Open.Profile} {M : Open.Model.{u} L} {n m : Nat}
  {B : Base (language L) n} {Γ : Ctx sig n m}
  {X W : Double.{u}} {e : Open.Env (stage B) m X}
  {A : Ty sig n m} {P : Ty sig n (m+1)}
  {x y f a : Tm sig n m} {T : FamilyAt X} {Z : FamilyAt T.total}
  (l : Legal (@M.table) Γ e) (d : Named (@M.table) e A T)
  (b : Named (@M.table) (e.extend T) P Z)
  (c : Segal.Covariant B Γ A P) (r : Edge B Γ A x y f)
  (u : HasType B Γ a (fiberAt P x))

def Endpoints (K : FamilyAt (prod X (geo line))) (s : K.Value)
    (h : WF B.cube B.faces) (i j : Tm sig n m) : Prop :=
  Eval (@M.table) e i ((K.elem s).pull (atZero e h)) ∧
  Eval (@M.table) e j ((K.elem s).pull (atOne e h))

include l d in
theorem edge :
    ∃ s : (T.pull (fst _ (geo line))).Value,
      Eval (@M.table) (e.over line) f.openSection ((T.pull (fst _ (geo line))).elem s) ∧
      Eval (@M.table) e f (close boundary₁ _ s) ∧
      Endpoints (M := M) (e := e) (T.pull (fst _ (geo line))) s r.src.regular.ctx.wf x y := by
  have h := r.src.regular.ctx.wf
  have k := enter M h d (F := line)
  obtain ⟨_,n,t⟩ := (openTerm M.valid M.ok r.arrow l).exists
  obtain ⟨s,p,q⟩ := openLine M r.arrow k n t
  obtain ⟨_,i,ti⟩ := (openTerm M.valid M.ok r.src l).exists
  obtain ⟨_,j,tj⟩ := (openTerm M.valid M.ok r.tgt l).exists
  have lo' := atFace M l h (edgeLow r) (.tyRefl (edgeLow r).regular.out.1)
    (k.atElem s) i p ti
  have hi' := atFace M l h (edgeHigh r) (.tyRefl (edgeHigh r).regular.out.1)
    (k.atElem s) j p tj
  exact ⟨s,p,q ▸ t,(atVertex lo' typedZero ⟨h,.refl typedZero⟩).symm ▸ ti,
    (atVertex hi' typedOne ⟨h,.refl typedOne⟩).symm ▸ tj⟩

include l b u in
theorem liftLine (s : (T.pull (fst _ (geo line))).Value)
    (p : Eval (@M.table) (e.over line) f.openSection ((T.pull (fst _ (geo line))).elem s)) :
    ∃ v : (along Z s).Value,
      Eval (@M.table) (e.over line) (chosenLift c.proof.term f a).openSection ((along Z s).elem v) ∧
      Eval (@M.table) e (chosenLift c.proof.term f a) (close lo _ v) ∧
      Endpoints (M := M) (e := e) (along Z s) v r.src.regular.ctx.wf a (action c.proof.term f a) := by
  have h := r.src.regular.ctx.wf
  have k := alongName M h b p
  obtain ⟨_,n,t⟩ := (openTerm M.valid M.ok (c.chosen r u) l).exists
  obtain ⟨v,q,j⟩ := openLine M (c.chosen r u) k n t
  obtain ⟨_,y,ty⟩ := (openTerm M.valid M.ok u l).exists
  obtain ⟨_,z,tz⟩ := (openTerm M.valid M.ok (c.act r u) l).exists
  let g := edgeAlong c.family r u
  have lo' := atFace M l h ((c.chosen r u).openBoundary h) (alongEq c.family (edgeLow r))
    (k.atElem v) y q ty
  have hi' := atFace M l h (g.endLine (c.chosen r u)) g.finish (k.atElem v) z q tz
  exact ⟨v,q,j ▸ t,(atVertex lo' typedZero ⟨h,.refl typedZero⟩).symm ▸ ty,
    (atVertex hi' typedOne ⟨h,.refl typedOne⟩).symm ▸ tz⟩

theorem reindex {K : FamilyAt (prod X (geo line))} {s : K.Value}
    {h : WF B.cube B.faces} (q : Endpoints (M := M) (e := e) K s h x y) (g : Hom W X) :
    Endpoints (M := M) (e := e.pull g) (K.pull (over g (geo line))) (s.pull (over g (geo line))) h x y :=
  ⟨eval_pull (M := M) h q.1 g,eval_pull (M := M) h q.2 g⟩

end Sections

end
end RSTT.Simplicial.Split.External
