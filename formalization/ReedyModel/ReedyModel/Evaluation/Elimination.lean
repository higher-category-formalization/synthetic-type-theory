import ReedyModel.Evaluation.Origin
import ReedyModel.Evaluation.Operations
/-!
# The two-variable motive and the computation of based J
-/
namespace RSTT.Simplicial.Split.Geometry.Graph
open Ordinary Descent Classifying Transfer Transfer.Double Families
open Coordinates (family sectionAt)
noncomputable section
universe u
variable {R : Evaluation.{u}} (h : Graph R)
  {n m : Nat} {B : Base theory.bare n} {Γ : Ctx sig n m}
  {X : Double.{u}} {e : Assignment B m X}
  {A : Ty sig n m} {a d : Tm sig n m} {P : Ty sig n (m+2)}

abbrev telescope (Γ : Ctx sig n m) (A : Ty sig n m) (a : Tm sig n m) :=
  (Γ.snoc A).snoc (.path (A.sub TSub.shift) (a.sub TSub.shift) (.var 0))

include h in
theorem parameters (p : Identity R) (l : Legal R Γ e)
    (u : IsType B Γ (Ty.jType A a P)) (s : HasType B Γ a A)
    (t : HasType B Γ d (Ty.atPath P a (.refl a))) :
    ∃ (v : Element admissible X) (C : TypeOver (spoke v).total)
      (b : (C.pull ((paths v.d).origin v.point)).Value),
      Named R e A v.type ∧ Reads R e a v ∧ Legal R (telescope Γ A a) (around e v) ∧
      Named R (around e v) P C ∧ Named R e (Ty.atPath P a (.refl a))
        (C.pull ((paths v.d).origin v.point)) ∧ R e d (C.pull ((paths v.d).origin v.point)) b := by
  obtain ⟨T,f⟩ := Geometry.form h.toLaws h.total l u.openPi.1
  obtain ⟨x,r⟩ := h.total l s f
  let v := (readValue x).val
  have j : Named R e A v.type := by
    have eq : v.type = T := (readValue x).property
    rw [eq]
    exact f
  have y : Reads R e a v := reads_at r
  have w := u.regular.ctx.wf
  have z : Legal R (telescope Γ A a) (around e v) :=
    h.snoc w (h.snoc w l j) (h.spokeName w j y)
  obtain ⟨C,k⟩ := Geometry.form h.toLaws h.total z u.openPi.2.openPi.2
  have b := k.substitute h.toWeakening h.sub (h.origin p w y)
  rw [Ty.ps_id,plug,← Ty.sub_comp] at b
  obtain ⟨c,g⟩ := h.total l t b
  exact ⟨v,C,c,j,y,z,k,b,g⟩

theorem jBeta (p : Identity R) (q : Products R)
    (u : IsType B Γ (Ty.jType A a P)) (s : HasType B Γ a A)
    (t : HasType B Γ d (Ty.atPath P a (.refl a))) :
    h.reader.coords.TermEq B Γ (.app (.app (.j (Ty.jType A a P) d) a) (.refl a)) d
      (Ty.atPath P a (.refl a)) := by
  apply h.termEq
  intro X e T r l k f
  obtain ⟨v,C,b,j,y,_,m,g,z⟩ := h.parameters p l u s t
  have a' := q.atVar (q.atVar (p.elim j y m z))
  have b' := h.sub (h.origin p u.regular.ctx.wf y) a'
  rw [Tm.ps_id,twice] at b'
  have β := Paths.curried_beta (a := v.point) (C := C.name) (basedJ v.d C.d) b
  have z' : R e (.app (.app (.j (Ty.jType A a P) d) a) (.refl a))
      (C.pull ((paths v.d).origin v.point)) b := by
    rw [← β]
    exact b'
  cases Named.unique h.unique g k
  cases h.unique k.presented z' f
  exact z

end
end RSTT.Simplicial.Split.Geometry.Graph
