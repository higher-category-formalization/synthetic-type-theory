import FreeSegal.Transport

/-!
# Transport after a mixed substitution

The same base section and lifted section work at every reindexing.
Their pullbacks are along a product with the identity of the line.
The family of the new lift is the pullback of the reindexed dependent
family along the new base edge.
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

variable {Δ Θ : Context (language L)}

/-- Values and endpoints of one open line in a given context. -/
def Presents (J : Shape interval) (K : FamilyAt (prod (M.space Θ) (geo line)))
    (s : K.Value) (b i j : Classifying.Value Θ) : Prop :=
  M.termAt b = close J K s ∧
    (K.elem s).pull (atZero (M.env Θ) Θ.wf.wf) = M.termAt i ∧
    (K.elem s).pull (atOne (M.env Θ) Θ.wf.wf) = M.termAt j

theorem close_pull (J : Shape interval) (K : FamilyAt (prod X (geo line)))
    (s : K.Value) (g : Hom W X) :
    (close J K s).pull g =
      close J (K.pull (over g (geo line))) (s.pull (over g (geo line))) :=
  congrArg (Elem.mk (close J K s).tag) (curry_pre g s.map).symm

theorem along_pull (Z : FamilyAt T.total) (s : (T.pull (fst X (geo line))).Value)
    (g : Hom W X) :
    (along Z s).pull (over g (geo line)) =
      along (T := T.pull g) (Z.pull (Split.lift T.d.p T.name g))
        (s.pull (over g (geo line))) := rfl

theorem presents_pull (J : Shape interval) (K : FamilyAt (prod (M.space Θ) (geo line)))
    (s : K.Value) (b i j : Classifying.Value Θ) (p : Presents M J K s b i j)
    (g : Classifying.Arrow Δ Θ) :
    let m := over (M.basic.eval g) (geo line)
    Presents M J (K.pull m) (s.pull m) (b.pull g) (i.pull g) (j.pull g) := by
  let r := M.basic.eval g
  let m := over r (geo line)
  have n : ∀ v : Classifying.Value Θ, M.termAt (v.pull g) = (M.termAt v).pull r :=
    fun v => (M.subTm g (M.basic.computes g) v).symm
  refine ⟨(n b).trans ((congrArg (fun z => Elem.pull z r) p.1).trans (close_pull _ _ _ _)),?_,?_⟩
  · exact (congrArg (fun z => Elem.pull z r) p.2.1).trans (n i).symm
  · exact (congrArg (fun z => Elem.pull z r) p.2.2).trans (n j).symm

variable (w : WFContext B Γ) (d : IsType B Γ A)
  (c : Covariant B Γ A P) (r : Edge B Γ A x y f)
  (u : HasType B Γ a (fiberAt P x))

/-- Compare the actual substituted terms, including their four endpoint
terms, to the pullbacks of one pair of sections. The same pair works
for every mixed point and ordinary substitution. -/
theorem mixed :
    ∃ (s : (baseLine M w d).Value) (v : (familyOn M w d c s).Value),
    ∀ {Δ : Context (language L)} (g : Classifying.Arrow Δ (fiber w)),
      let m := over (M.basic.eval g) (geo line)
      Presents M boundary₁ ((baseLine M w d).pull m) (s.pull m)
        ((sectionAt w r.arrow).pull g) ((sectionAt w r.src).pull g) ((sectionAt w r.tgt).pull g) ∧
      Presents M lo ((familyOn M w d c s).pull m) (v.pull m)
        ((sectionAt w (c.chosen r u)).pull g) ((sectionAt w u).pull g)
        ((sectionAt w (c.act r u)).pull g) := by
  obtain ⟨s,v,b,l,h,q,i,j⟩ := transport M w d c r u
  refine ⟨s,v,?_⟩
  intro Δ g
  exact ⟨presents_pull M boundary₁ (baseLine M w d) s (sectionAt w r.arrow)
      (sectionAt w r.src) (sectionAt w r.tgt) ⟨b,l,h⟩ g,
    presents_pull M lo (familyOn M w d c s) v (sectionAt w (c.chosen r u))
      (sectionAt w u) (sectionAt w (c.act r u)) ⟨q,i,j⟩ g⟩

/-- The argument in `mixed` is literally the action of the substituted
witness on the substituted input, including the dependency on points. -/
theorem action_pull (g : Classifying.Arrow Δ (fiber w)) :
    ((sectionAt w (c.act r u)).pull g).expr =
      action (g.tm c.proof.term) (g.tm f) (g.tm a) := by
  change ((action c.proof.term f a).ps g.map.points).sub g.map.terms = _
  rw [action_ps,action_sub]
  rfl

end
end RSTT.Simplicial.Split.FreeSegal.Transport
