import ReedyModel.Evaluation.Union
/-!
# Existence of the reflexivity and J readings
-/
namespace RSTT.Simplicial.Split.Geometry.Consistent
open Ordinary Descent Transfer Transfer.Double Families Graph
noncomputable section
universe u
variable {R : Evaluation.{u}} (h : Consistent R)
  {n m : Nat} {B : Base theory.bare n} {Γ : Ctx sig n m}
  {X : Double.{u}} {e : Assignment B m X}
  {A : Ty sig n m} {a d : Tm sig n m} {v : Element admissible X}

include h

theorem spoke (w : WF B.cube B.faces) (t : Named R e A v.type) (r : Reads R e a v) :
    Named R (e.extend v.type) (.path (A.sub TSub.shift) (a.sub TSub.shift) (.var 0))
      (Graph.spoke v) := by
  have k := t.substitute h.toWeakening h.sub (h.laws.drop w v.type)
  have j := h.sub (h.laws.drop w v.type) r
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

theorem baseCase (p : Graph.Identity R) (w : WF B.cube B.faces) (r : Reads R e a v) :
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

theorem refl (s : ReadsAt R B Γ a A) : ReadsAt R B Γ (.refl a) (.path A a a) := by
  intro X e l
  obtain ⟨T,k,x,t⟩ := s l
  let v := (readValue x).val
  have eq : v.type = T := (readValue x).property
  have r : Reads R e a v := reads_at t
  have j : Named R e A v.type := by rw [eq]; exact k
  have q := h.identity.refl r
  refine ⟨(zeroPath v).type,?_,_,q⟩
  let z : v.type.Value := ⟨v.point,rfl⟩
  have u : (zeroPath v).type = TypeOver.identity v.type z z :=
    congrArg (Family.mk (zeroPath v).d)
      (congrArg (fun f => Hom.comp f v.point) (paths v.d).factors)
  rw [u]
  exact .path j r r

theorem elim {P : Ty sig n (m+2)} (w : WF B.cube B.faces)
    (u : Forms R B Γ (Ty.jType A a P)) (y : ReadsAt R B Γ a A)
    (z : ReadsAt R B Γ d (Ty.atPath P a (.refl a))) :
    ReadsAt R B Γ (.j (Ty.jType A a P) d) (Ty.jType A a P) := by
  intro X e l
  obtain ⟨T,k,x,t⟩ := y l
  let v := (readValue x).val
  have eq : v.type = T := (readValue x).property
  have r : Reads R e a v := reads_at t
  have j : Named R e A v.type := by rw [eq]; exact k
  have b := h.spoke w j r
  obtain ⟨_,q⟩ := u l
  cases q with
  | pi a₁ b₁ =>
    cases Named.unique h.unique j a₁
    cases b₁ with
    | pi a₂ b₂ =>
      cases Named.unique h.unique b a₂
      have c := b₂.substitute h.toWeakening h.sub (h.baseCase h.identity w r)
      rw [Ty.ps_id,plug,← Ty.sub_comp] at c
      obtain ⟨_,g⟩ := h.atName z l c
      exact ⟨_,.pi j (.pi b b₂),_,h.identity.elim j r b₂ g⟩

end
end RSTT.Simplicial.Split.Geometry.Consistent
