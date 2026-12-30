import FreeSegal.Ends

/-!
# Reading covariant transport (RS §8)

At a legal context the interpretation of an edge is a line section.
The chosen lift is a section of the dependent family pulled back along
that line. Its source and target coincide with the readings of the
input and of the action term. These are equations of elements of the
split model. The covariance witness is supplied by a derivation.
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

abbrev atZero (e : Env (stage B) m X) (h : WF B.cube B.faces) :=
  vertex e lo typedZero ⟨h,.refl typedZero⟩

abbrev atOne (e : Env (stage B) m X) (h : WF B.cube B.faces) :=
  vertex e hi typedOne ⟨h,.refl typedOne⟩

variable (w : WFContext B Γ) (d : IsType B Γ A)
  (c : Covariant B Γ A P) (r : Edge B Γ A x y f)
  (u : HasType B Γ a (fiberAt P x))

abbrev baseLine :=
  (M.typeAt (family w d)).pull (fst _ (geo line))

abbrev familyOn (s : (baseLine M w d).Value) :=
  along (T := M.typeAt (family w d)) (M.typeAt (family (.snoc w d) c.family)) s

theorem edge :
    ∃ s : (baseLine M w d).Value,
      Eval (@M.table) ((M.env (fiber w)).over line) f.openSection ((baseLine M w d).elem s) ∧
      M.termAt (sectionAt w r.arrow) = close boundary₁ (baseLine M w d) s ∧
      ((baseLine M w d).elem s).pull (atZero (M.env (fiber w)) w.wf) = M.termAt (sectionAt w r.src) ∧
      ((baseLine M w d).elem s).pull (atOne (M.env (fiber w)) w.wf) = M.termAt (sectionAt w r.tgt) := by
  have k : Named (@M.table) ((M.env (fiber w)).over line) (A.ps .weaken) (baseLine M w d) :=
    enter M w.wf (M.typeName (family w d))
  obtain ⟨s,p,q⟩ := openLine M r.arrow k (M.valueExists (sectionAt w r.arrow)).choose_spec.1
    (M.valueRead (sectionAt w r.arrow))
  have z := M.legal (fiber w)
  have l := atFace M z w.wf (edgeLow r) (.tyRefl (edgeLow r).regular.out.1)
    (k.atElem s) (M.valueExists (sectionAt w r.src)).choose_spec.1 p (M.valueRead (sectionAt w r.src))
  have h := atFace M z w.wf (edgeHigh r) (.tyRefl (edgeHigh r).regular.out.1)
    (k.atElem s) (M.valueExists (sectionAt w r.tgt)).choose_spec.1 p (M.valueRead (sectionAt w r.tgt))
  exact ⟨s,p,q,atVertex l typedZero ⟨w.wf,.refl typedZero⟩,
    atVertex h typedOne ⟨w.wf,.refl typedOne⟩⟩

/-- The lift and both of its endpoints in the actual dependent family.
The section comes from the term `chosenLift` in the type theory. -/
theorem lift (s : (baseLine M w d).Value)
    (p : Eval (@M.table) ((M.env (fiber w)).over line) f.openSection ((baseLine M w d).elem s)) :
    ∃ v : (familyOn M w d c s).Value,
      Eval (@M.table) ((M.env (fiber w)).over line) (chosenLift c.proof.term f a).openSection
        ((familyOn M w d c s).elem v) ∧
      M.termAt (sectionAt w (c.chosen r u)) = close lo (familyOn M w d c s) v ∧
      ((familyOn M w d c s).elem v).pull (atZero (M.env (fiber w)) w.wf) =
        M.termAt (sectionAt w u) ∧
      ((familyOn M w d c s).elem v).pull (atOne (M.env (fiber w)) w.wf) =
        M.termAt (sectionAt w (c.act r u)) := by
  have k : Named (@M.table) ((M.env (fiber w)).over line)
      (through P f.openSection) (familyOn M w d c s) :=
    alongName M w.wf (M.typeName (family (.snoc w d) c.family)) p
  let y := sectionAt w (c.chosen r u)
  obtain ⟨v,q,b⟩ := openLine M (c.chosen r u) k (M.valueExists y).choose_spec.1 (M.valueRead y)
  have z := M.legal (fiber w)
  let e := edgeAlong c.family r u
  have l := atFace M z w.wf ((c.chosen r u).openBoundary w.wf) (alongEq c.family (edgeLow r))
    (k.atElem v) (M.valueExists (sectionAt w u)).choose_spec.1 q (M.valueRead (sectionAt w u))
  have h := atFace M z w.wf (e.endLine (c.chosen r u)) e.finish
    (k.atElem v) (M.valueExists (sectionAt w (c.act r u))).choose_spec.1 q (M.valueRead (sectionAt w (c.act r u)))
  exact ⟨v,q,b,atVertex l typedZero ⟨w.wf,.refl typedZero⟩,
    atVertex h typedOne ⟨w.wf,.refl typedOne⟩⟩

/-- A simultaneous comparison of the base arrow, the chosen lift and
the action. All four endpoint equations retain the original context. -/
theorem transport :
    ∃ (s : (baseLine M w d).Value) (v : (familyOn M w d c s).Value),
      M.termAt (sectionAt w r.arrow) = close boundary₁ (baseLine M w d) s ∧
      ((baseLine M w d).elem s).pull (atZero (M.env (fiber w)) w.wf) = M.termAt (sectionAt w r.src) ∧
      ((baseLine M w d).elem s).pull (atOne (M.env (fiber w)) w.wf) = M.termAt (sectionAt w r.tgt) ∧
      M.termAt (sectionAt w (c.chosen r u)) = close lo (familyOn M w d c s) v ∧
      ((familyOn M w d c s).elem v).pull (atZero (M.env (fiber w)) w.wf) =
        M.termAt (sectionAt w u) ∧
      ((familyOn M w d c s).elem v).pull (atOne (M.env (fiber w)) w.wf) =
        M.termAt (sectionAt w (c.act r u)) := by
  obtain ⟨s,p,b,x,y⟩ := edge M w d r
  obtain ⟨v,_,q,i,j⟩ := lift M w d c r u s p
  exact ⟨s,v,b,x,y,q,i,j⟩

end
end RSTT.Simplicial.Split.FreeSegal.Transport
