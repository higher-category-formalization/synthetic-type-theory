import SimplicialModels.Rebase

/-!
# Ordinary renaming, including weakening
-/
namespace RSTT.Simplicial.Families
open Ordinary Transfer Transfer.Double

universe u v
variable {n m l : Nat} {B : Base theory n} {a : Kind} {G : Profile m} {H : Profile l}
  {r : Fin m → Fin l} {X : Double.{u}} {W : Double.{v}} {t : Tm sig n m}
  {I : Cube sig} {D : Shape I}

abbrev Aligned (G : Profile m) (H : Profile l) (r : Fin m → Fin l) : Prop :=
  ∀ i, H (r i) = G i

theorem Aligned.lift (h : Aligned G H r) (a : Kind) :
    Aligned (more G a) (more H a) (up r) :=
  Fin.cases rfl (fun i => h i)

def Env.rename (e : Env X W B H) (h : Aligned G H r) : Env X W B G :=
  ⟨e.pt,fun i => (h i) ▸ e.tm (r i)⟩

@[ext] theorem Env.ext {e d : Env X W B G} (h : e.pt = d.pt) (j : ∀ i, e.tm i = d.tm i) :
    e = d := by
  cases e; cases d; cases h; cases funext j; rfl

theorem Env.rename_pull (e : Env X W B H) (h : Aligned G H r) {V : Double}
    (f : Hom V W) : (e.pull f).rename h = (e.rename h).pull f := by
  refine Env.ext rfl ?_
  intro i
  change (show Hom V ((G i).obj X) from (h i) ▸ (e.tm (r i)).comp f) = (show Hom W ((G i).obj X) from
    (h i) ▸ (e.tm (r i))).comp f
  exact (show ∀ (a b : Kind) (k : a = b) (x : Hom W (a.obj X)),
      (show Hom V (b.obj X) from k ▸ x.comp f) =
        (show Hom W (b.obj X) from k ▸ x).comp f by intros; subst_vars; rfl) _ _ (h i) _

theorem Env.rename_newest (e : Env X W B H) (h : Aligned G H r) (a : Kind) :
    (e.newest a).rename (h.lift a) = (e.rename h).newest a := by
  refine Env.ext rfl ?_
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    have q := congrArg (fun x => Env.tm x i) (e.rename_pull h (fst W (a.obj X)))
    exact q

theorem Env.rename_fresh (e : Env X W B H) (h : Aligned G H r) (D : Shape I) :
    (e.fresh D).rename h = (e.rename h).fresh D :=
  Env.ext rfl fun i =>
    let q := congrArg (fun x => Env.tm x i) (e.rename_pull h (fst W (geo D)))
    q

theorem Code.rename (d : Code B G t a) (h : Aligned G H r) :
    ∃ k : Code B H (t.ren r) a, ∀ {Y : Double.{u}} {Z : Double.{max u v}} (e : Env Y Z B H),
      k.run e = d.run (e.rename h) := by
  induction d generalizing l with
  | @var _ _ _ G j =>
    refine ⟨(h j) ▸ Code.var (r j),?_⟩
    intro Y Z e
    exact (show ∀ (a : Kind) (k : H (r j) = a),
      Code.run (a := a) (t := .var (r j)) (k ▸ Code.var (r j)) e =
        (show Hom Z (a.obj Y) from k ▸ e.tm (r j)) by
        intro a k; cases k; rfl) _ (h j)
  | @lam _ _ _ _ _ a _ _ ih =>
    obtain ⟨x,hx⟩ := ih (h.lift a)
    refine ⟨.lam x,?_⟩
    intro Y Z e
    erw [openLam,openLam,hx,Env.rename_newest]
  | app _ _ ih ik =>
    obtain ⟨x,hx⟩ := ih h
    obtain ⟨y,hy⟩ := ik h
    refine ⟨.app x y,?_⟩
    intro Y Z e
    erw [runApp,runApp,hx,hy]
  | abs _ ih =>
    obtain ⟨x,hx⟩ := ih h
    refine ⟨.abs x,?_⟩
    intro Y Z e
    erw [openAbs,openAbs,hx,Env.rename_fresh]
  | eval _ hs v ih =>
    obtain ⟨x,hx⟩ := ih h
    refine ⟨.eval x hs v,?_⟩
    intro Y Z e
    erw [runEval,runEval,hx]
    rfl
  | paste _ g ih =>
    obtain ⟨x,hx⟩ := ih h
    refine ⟨.paste x g,?_⟩
    intro Y Z e
    erw [runPaste,runPaste,hx]
    rfl

end RSTT.Simplicial.Families
