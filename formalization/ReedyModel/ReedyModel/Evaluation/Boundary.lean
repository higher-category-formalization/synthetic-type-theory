import ReedyModel.Evaluation.AtStage
import ReedyModel.Evaluation.Sections

/-!
# Computing on the prescribed face

Open the section on the whole shape, then restrict to the boundary
and finally substitute the given point. The graph only has to know
how to open a section in the generic point context.
-/
namespace RSTT.Simplicial.Split.Geometry.Graph
open Ordinary Descent Classifying Transfer Transfer.Double Families
noncomputable section
universe u
variable {R : Evaluation.{u}} (h : Graph R)
  {n m : Nat} {B : Base theory.bare n} {Γ : Ctx sig n m}
  {I : Cube sig} {φ ψ : Shape I} {s : Point sig n}
  {X : Double.{u}} {e : Assignment B m X}

include h in
theorem atPoint (hs : Typed B.cube s I) (d : Holds B (φ.atPoint s)) :
    Move R (e.over φ) e (.single s) Tm.var (pair (.id _) (point e.pts hs d)) := by
  refine ⟨⟨.member hs d,?_⟩,fun i => h.var e i⟩
  exact congrArg (fun f => Hom.comp (snd _ _) f) (member (R := admissible) e.pts hs d)

theorem boundaryEq (p : Extensions R) {f : Tm sig n m} {D : Ty sig (n+1) m} {a}
    (v : HasType B Γ f (.ext φ ψ D a)) (hs : Typed B.cube s I) (d : Holds B (φ.atPoint s)) :
    h.reader.coords.TermEq B Γ (.eval f s) (a.ps (.single s)) (D.ps (.single s)) := by
  apply h.termEq
  intro X e U z l t r
  obtain ⟨T,k⟩ := Geometry.form h.toLaws h.total l v.regular.out
  obtain ⟨u,g⟩ := h.total l v k
  cases k with
  | @ext _ _ _ _ _ _ _ _ _ _ Z i b j y =>
    have o := p.openAt i g
    have q := h.sub (h.restrict d.context i) o
    rw [Tm.ps_id,Tm.sub_id] at q
    have k := (Extension.openBody (p := Z.d.p) (a := Z.name) (i := embed i)
      (b := b) u).boundary
    erw [k] at q
    have a' := h.sub (h.atPoint hs d) q
    have b' := h.sub (h.atPoint hs d) y
    have j' := (h.boundary d.context i j).substitute h.toWeakening h.sub (h.atPoint hs d)
    rw [Ty.sub_id] at j'
    rw [Tm.sub_id] at b'
    simp only [Tm.sub_id,Tm.openSection,Tm.ps,Tm.ps_comp,PSub.weaken_single,Tm.ps_id,
      Point.subst,PSub.single] at a'
    cases Named.unique h.unique j' t
    cases h.unique t.presented a' r
    exact b'

end
end RSTT.Simplicial.Split.Geometry.Graph
