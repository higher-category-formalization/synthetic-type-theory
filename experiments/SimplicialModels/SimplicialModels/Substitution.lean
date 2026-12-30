import SimplicialModels.Rename

/-!
# Simultaneous substitution

Lifting a substitution under ordinary abstraction uses renaming. Under
shape abstraction it uses base change. The equations identify evaluation
after substitution with precomposition in the split model.
-/
namespace RSTT.Simplicial.Families
open Ordinary Transfer Transfer.Double

universe u v
variable {n m l : Nat} {B : Base theory n} {a : Kind} {G : Profile m} {H : Profile l}
  {σ : TSub sig n m l} {X : Double.{u}} {W : Double.{v}} {t : Tm sig n m}
  {I : Cube sig} {D : Shape I}

abbrev Images (B : Base theory n) (G : Profile m) (H : Profile l) (σ : TSub sig n m l) :=
  ∀ i, Code B H (σ i) (G i)

noncomputable def Env.replace (e : Env X W B H) (x : Images B G H σ) : Env X W B G :=
  ⟨e.pt,fun i => (x i).run e⟩

private theorem selectFin {m} {A : Fin m → Type} {P : ∀ i, A i → Prop}
    (e : ∀ i, ∃ a, P i a) : ∃ a : ∀ i, A i, ∀ i, P i (a i) := by
  induction m with
  | zero => exact ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
  | succ m ih =>
    obtain ⟨x,hx⟩ := e 0
    obtain ⟨f,hf⟩ := ih (A := fun (i : Fin m) => A i.succ)
      (P := fun i => P i.succ) (fun i => e i.succ)
    exact ⟨Fin.cases x f,Fin.cases hx hf⟩

theorem Images.lift (x : Images B G H σ) (a : Kind) :
    ∃ y : Images B (more G a) (more H a) σ.lift,
      ∀ {Y : Double.{u}} {Z : Double.{max u v}} (e : Env Y Z B H),
      (e.newest a).replace y = (e.replace x).newest a := by
  have h : Aligned H (more H a) Fin.succ := fun _ => rfl
  obtain ⟨s,hs⟩ := selectFin (fun i => Code.rename.{u,v} (x i) h)
  refine ⟨Fin.cases (.var 0) s,?_⟩
  intro Y Z e
  refine Env.ext rfl ?_
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact hs i (e.newest a)

theorem Images.weaken (x : Images B G H σ) (w : WF B.cube B.faces) (D : Shape I) :
    ∃ y : Images (B.over D) G H (TSub.ps .weaken σ),
      ∀ {Y : Double.{u}} {Z : Double.{max u v}} (e : Env Y Z B H),
      (e.fresh D).replace y = (e.replace x).fresh D := by
  obtain ⟨s,hs⟩ := selectFin (fun i => Code.rebase.{u,v} (x i) (BaseMap.enter w D))
  exact ⟨s,fun e => Env.ext rfl fun i => hs i (e.fresh D)⟩

theorem Code.subst (d : Code B G t a) (w : WF B.cube B.faces) (x : Images B G H σ) :
    ∃ k : Code B H (t.sub σ) a, ∀ {Y : Double.{u}} {Z : Double.{max u v}} (e : Env Y Z B H),
      k.run e = d.run (e.replace x) := by
  induction d generalizing l with
  | var j => exact ⟨x j,fun _ => rfl⟩
  | @lam _ _ _ _ _ a _ _ ih =>
    obtain ⟨y,hy⟩ := Images.lift.{u,v} x a
    obtain ⟨f,hf⟩ := ih w y
    refine ⟨.lam f,?_⟩
    intro Y Z e
    erw [openLam,openLam,hf,hy]
  | app _ _ ih ik =>
    obtain ⟨f,hf⟩ := ih w x
    obtain ⟨g,hg⟩ := ik w x
    refine ⟨.app f g,?_⟩
    intro Y Z e
    erw [runApp,runApp,hf,hg]
  | @abs _ _ B _ _ _ D _ _ ih =>
    obtain ⟨y,hy⟩ := Images.weaken.{u,v} x w D
    obtain ⟨f,hf⟩ := ih (BaseMap.enter (B := B) w D).wf y
    refine ⟨.abs f,?_⟩
    intro Y Z e
    erw [openAbs,openAbs,hf,hy]
  | eval _ hs v ih =>
    obtain ⟨f,hf⟩ := ih w x
    refine ⟨.eval f hs v,?_⟩
    intro Y Z e
    erw [runEval,runEval,hf]
    rfl
  | paste _ g ih =>
    obtain ⟨f,hf⟩ := ih w x
    refine ⟨.paste f g,?_⟩
    intro Y Z e
    erw [runPaste,runPaste,hf]
    rfl

end RSTT.Simplicial.Families
