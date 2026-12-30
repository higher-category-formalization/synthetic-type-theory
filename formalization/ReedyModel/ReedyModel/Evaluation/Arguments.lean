import ReedyModel.Evaluation.Union
/-!
# Existence of readings at elimination spines
-/
namespace RSTT.Simplicial.Split.Geometry.Consistent
open Ordinary Descent Transfer Transfer.Double Families Graph
noncomputable section
universe u
variable {R : Evaluation.{u}} (h : Consistent R)
  {n m : Nat} {B : Base theory.bare n} {Γ : Ctx sig n m}
  {X : Double.{u}} {e : Assignment B m X}
  {A : Ty sig n m} {a f : Tm sig n m} {v : Element admissible X}
  {P : Ty sig n (m+1)} {T : TypeOver X} {s : T.Value}

include h

theorem single (w : WF B.cube B.faces) (r : R e a T s) :
    Move R (e.extend T) e Point.var (.one a) (Split.graph s) := by
  refine ⟨⟨.id w,rfl⟩,?_⟩
  intro i
  cases i using Fin.cases with
  | zero => exact reads_at (T := T) (s := s) r
  | succ i => exact h.var e i

theorem instantiated (w : WF B.cube B.faces) {Z : TypeOver T.total}
    (b : Named R (e.extend T) P Z) (r : R e a T s) :
    Named R e (P.sub (.one a)) (Z.pull (Split.graph s)) := by
  have k := b.substitute h.toWeakening h.sub (h.single w r)
  rw [Ty.ps_id] at k
  exact k

theorem applyArg (w : WF B.cube B.faces) (p : ReadsAt R B Γ f (.pi A P))
    (t : ReadsAt R B Γ a A) : ReadsAt R B Γ (.app f a) (P.sub (.one a)) := by
  intro X e l
  obtain ⟨_,b,_,u⟩ := p l
  cases b with
  | pi d c =>
    obtain ⟨_,r⟩ := h.atName t l d
    have k := h.sub (h.single w r) (h.products.atVar u)
    rw [Tm.ps_id,Tm.expand,Tm.sub,Tm.drop_inst] at k
    exact ⟨_,h.instantiated w c r,_,k⟩

theorem atMember {I : Cube sig} {ψ : Shape I} {s : Point sig n}
    (hs : Typed B.cube s I) (d : Holds B (ψ.atPoint s)) :
    Move R (e.over ψ) e (.single s) Tm.var (pair (.id _) (point e.pts hs d)) :=
  ⟨⟨.member hs d,congrArg (fun f => Hom.comp (snd _ _) f) (member (R := admissible) e.pts hs d)⟩,
    fun i => h.var e i⟩

theorem eval {I : Cube sig} {φ ψ : Shape I} {s : Point sig n} {D b}
    (hs : Typed B.cube s I) (d : Holds B (ψ.atPoint s))
    (p : ReadsAt R B Γ f (.ext φ ψ D b)) : ReadsAt R B Γ (.eval f s) (D.ps (.single s)) := by
  intro X e l
  obtain ⟨_,u,_,k⟩ := p l
  cases u with
  | ext i v y =>
    have j := v.substitute h.toWeakening h.sub (h.atMember hs d)
    rw [Ty.sub_id] at j
    have z := h.sub (h.atMember hs d) (h.extensions.openAt i k)
    simp only [Tm.sub_id,Tm.openSection,Tm.ps,Tm.ps_comp,PSub.weaken_single,Tm.ps_id,
      Point.subst,PSub.single] at z
    exact ⟨_,j,_,z⟩

end
end RSTT.Simplicial.Split.Geometry.Consistent
