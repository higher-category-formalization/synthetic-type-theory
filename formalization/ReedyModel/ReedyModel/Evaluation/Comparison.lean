import ReedyModel.Evaluation.Elimination

/-!
# Comparing two readings of the curried eliminator

The two annotations may differ. Equality of the open motives is
used before forming the result, over the telescope of the first
eliminator. No injectivity of a semantic product is required.
-/
namespace RSTT.Simplicial.Split.Geometry.Graph
open Ordinary Descent Classifying Transfer Transfer.Double Families
open Coordinates (family sectionAt)
noncomputable section
universe u
variable {R : Evaluation.{u}} (h : Graph R)
  {n m : Nat} {B : Base theory.bare n} {Γ : Ctx sig n m}

theorem identify {A a} (w : WFContext B Γ) (x : HasType B Γ a A)
    {T : TypeOver (h.reader.env (Coordinates.fiber w)).space} {s : T.Value}
    (k : Named R (h.atEnv (Coordinates.fiber w)) A T)
    (r : R (h.atEnv (Coordinates.fiber w)) a T s) :
    h.reader.coords.val (sectionAt w x) = ⟨T.d,s.map⟩ := by
  refine Reads.unique h.unique (h.valueRead (sectionAt w x)) (reads_at (s := s) (T := T) r)
    (h.presented (sectionAt w x)) ?_
  exact (h.valueType _).trans ((Named.unique h.unique (h.typeName (sectionAt w x).code) k).trans
    (congrArg (Family.mk T.d) s.lies.symm))

theorem jEq (p : Identity R) {A A' a a' P P' d d'}
    (u : TyEq B Γ (Ty.jType A a P) (Ty.jType A' a' P'))
    (e : TyEq B Γ A A') (v : TmEq B Γ a a' A)
    (r : TyEq B Γ (Ty.atPath P a (.refl a)) (Ty.atPath P' a' (.refl a')))
    (t : TmEq B Γ d d' (Ty.atPath P a (.refl a))) :
    h.reader.coords.TypeEq B ((Γ.snoc A).snoc (.path (A.sub TSub.shift) (a.sub TSub.shift) (.var 0))) P P' →
    h.reader.coords.TypeEq B Γ A A' → h.reader.coords.TermEq B Γ a a' A →
    h.reader.coords.TypeEq B Γ (Ty.atPath P a (.refl a)) (Ty.atPath P' a' (.refl a')) →
    h.reader.coords.TermEq B Γ d d' (Ty.atPath P a (.refl a)) →
    ∀ w : WFContext B Γ,
    h.reader.coords.val (sectionAt w (.idElim u.regular.out.1 v.regular.out.2.1 t.regular.out.2.1)) =
    h.reader.coords.val (sectionAt w (.idElim u.regular.out.2 (.conv v.regular.out.2.2 e)
      (.conv t.regular.out.2.2 r))) := by
  intro c l g _ j w
  let E := h.atEnv (Coordinates.fiber w)
  have z : Legal R Γ E := (h.reader.assemble w).property
  obtain ⟨x,C,b,f,y,o,k,i,r₀⟩ :=
    h.parameters p z u.regular.out.1 v.regular.out.2.1 t.regular.out.2.1
  have f' := h.changeType z l e.regular.out.1 e.regular.out.2 f
  have y' : Reads R E a' x :=
    h.changeTerm z g v.regular.out.2.1 v.regular.out.2.2 f y
  have k' := h.changeType o c (motive u).regular.out.1 (motive u).regular.out.2 k
  have r' := h.changeTerm z j t.regular.out.2.1 t.regular.out.2.2 i r₀
  have a₁ : Named R E (Ty.jType A a P) (jResult x C) :=
    .pi f (.pi (h.spokeName w.wf f y) k)
  have a₂ : Named R E (Ty.jType A' a' P') (jResult x C) :=
    .pi f' (.pi (h.spokeName w.wf f' y') k')
  exact (h.identify w _ a₁ (p.elim f y k r₀)).trans
    (h.identify w _ a₂ (p.elim f' y' k' r')).symm

end
end RSTT.Simplicial.Split.Geometry.Graph
