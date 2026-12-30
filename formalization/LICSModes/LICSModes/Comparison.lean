import LICSModes.Extension

/-!
The composition and identity comparisons of Proposition 8, at the
level of the syntax. A presentation records the generic introduction
and its dependent elimination property. Comparing two presentations
produces both terms and both homotopies.
-/
namespace RSTT.LICS
open Mode
variable {n : Nat} {Γ : Ctx n}

def plug (u : Expr (n+1)) : Subst (n+1) (n+1) := Fin.cases u wk

theorem Expr.drop_plug (t : Expr n) (u : Expr (n+1)) :
    (t.ren Fin.succ).sub (plug u) = t.ren Fin.succ := by
  rw [ren_sub,← var_ren]; rfl

theorem Expr.insert_single (t u : Expr (n+1)) :
    (t.ren (up Fin.succ)).sub (single u) = t.sub (plug u) := by
  rw [ren_sub]
  congr 1; funext i; cases i using Fin.cases <;> rfl

theorem Expr.plug_plug (t u v : Expr (n+1)) :
    (t.sub (plug u)).sub (plug v) = t.sub (plug (u.sub (plug v))) := by
  rw [sub_sub]
  congr 1; funext i; cases i using Fin.cases <;> rfl

theorem plug_ok {μ ν A Y} {u : Expr (n+1)}
    (h : Derives ((Γ.snoc μ A).lock ν) (.tm u (Expr.ren Fin.succ Y))) :
    Morph (Γ.snoc μ A) (Γ.snoc ν Y) (plug u) := by
  apply Morph.pair (.proj Γ μ A)
  rw [wk,Expr.var_ren]; exact h

theorem plug_congr {μ ν A X Y} {g f f' : Expr (n+1)}
    (b : Derives (Γ.snoc ν X) (.tm g (Expr.ren Fin.succ Y)))
    (e : Derives ((Γ.snoc μ A).lock ν) (.eq f f' (X.ren Fin.succ))) :
    Derives (Γ.snoc μ A) (.eq (g.sub (plug f)) (g.sub (plug f')) (Y.ren Fin.succ)) := by
  have h := Derives.congr e (b.ren ((RenOK.wk Γ μ A).up ν X))
  simpa only [Expr.insert_single, Expr.ren_succ, Expr.drop_single] using h

/-- An equivalence described by open terms with one free argument.
The witnesses are ordinary path terms in the corresponding telescopes. -/
def EquivOver (Γ : Ctx n) (X Y : Expr n) : Prop :=
  ∃ f g p q : Expr (n+1),
    Derives (Γ.snoc plain X) (.tm f (Y.ren Fin.succ)) ∧
    Derives (Γ.snoc plain Y) (.tm g (X.ren Fin.succ)) ∧
    Derives (Γ.snoc plain X) (.tm p (.path (X.ren Fin.succ) (g.sub (plug f)) (.var 0))) ∧
    Derives (Γ.snoc plain Y) (.tm q (.path (Y.ren Fin.succ) (f.sub (plug g)) (.var 0)))

structure Presents (Γ : Ctx n) (μ : Mode) (A X : Expr n) (x : Expr (n+1)) : Prop where
  type : Derives Γ (.ty X)
  term : Derives (Γ.snoc μ A) (.tm x (X.ren Fin.succ))
  dense : Dense (Γ.snoc μ A) (Γ.snoc plain X) (plug x)

namespace Presents
variable {μ ν : Mode} {A X Y : Expr n} {x y f g : Expr (n+1)}

theorem ordinary (a : Derives Γ (.ty A)) : Presents Γ plain A A (.var 0) := by
  refine ⟨a,.last (refl _) _ _,?_⟩
  have e : plug (.var 0 : Expr (n+1)) = Expr.var := by
    funext i; cases i using Fin.cases <;> rfl
  rw [e]; exact .ident _

theorem one (a : Derives (Γ.lock μ) (.ty A)) :
    Presents Γ μ A (.box μ A) (.intro μ (.var 0)) :=
  ⟨.box a,.intro (.last (refl _) _ _),.modal (ν := plain) a⟩

theorem two (a : Derives (Γ.lock (ν ⋆ μ)) (.ty A)) :
    Presents Γ (ν ⋆ μ) A (.box ν (.box μ A)) (.intro ν (.intro μ (.var 0))) := by
  have aa : Derives (Γ.lock ν) (.ty (.box μ A)) := by
    apply Derives.box; rwa [Ctx.lock_lock]
  refine ⟨.box aa,?_,?_⟩
  · apply Derives.intro
    apply Derives.intro
    rw [Ctx.lock_lock]
    exact .last (refl _) _ _
  · have d := (Dense.modal (ν := ν) (μ := μ) a).comp
      (Dense.modal (ν := plain) (μ := ν) aa)
    have e : (fun i => ((branch ν : Subst (n+1) (n+1)) i).sub (branch μ)) =
        plug (.intro ν (.intro μ (.var 0))) := by
      funext i; cases i using Fin.cases <;> rfl
    rw [e] at d
    exact d

theorem compare (a : Presents Γ μ A X x) (b : Presents Γ μ A Y y) :
    ∃ f : Expr (n+1), Derives (Γ.snoc plain X) (.tm f (Y.ren Fin.succ)) ∧
      Derives (Γ.snoc μ A) (.eq (f.sub (plug x)) y (Y.ren Fin.succ)) := by
  have c : Derives (Γ.snoc plain X) (.ty (Y.ren Fin.succ)) := b.type.weaken _ _
  obtain ⟨f,h,k⟩ := a.dense.extend c (b := y) (by rw [Expr.drop_plug]; exact b.term)
  rw [Expr.drop_plug] at k
  exact ⟨f,h,k⟩

theorem roundTrip (a : Presents Γ μ A X x)
    (hf : Derives (Γ.snoc plain X) (.tm f (Y.ren Fin.succ)))
    (hg : Derives (Γ.snoc plain Y) (.tm g (X.ren Fin.succ)))
    (ef : Derives (Γ.snoc μ A) (.eq (f.sub (plug x)) y (Y.ren Fin.succ)))
    (eg : Derives (Γ.snoc μ A) (.eq (g.sub (plug y)) x (X.ren Fin.succ))) :
    ∃ p, Derives (Γ.snoc plain X)
      (.tm p (.path (X.ren Fin.succ) (g.sub (plug f)) (.var 0))) := by
  apply a.dense.unique (a.type.weaken _ _) _ (.last (refl _) _ _)
  · rw [Expr.plug_plug,Expr.drop_plug]
    exact .eqTrans (plug_congr (ν := plain) hg ef) eg
  · have h := hg.sub (plug_ok (ν := plain) hf).ok
    simpa only [Judg.sub,Expr.drop_plug] using h

theorem equiv (a : Presents Γ μ A X x) (b : Presents Γ μ A Y y) : EquivOver Γ X Y := by
  obtain ⟨f,hf,ef⟩ := a.compare b
  obtain ⟨g,hg,eg⟩ := b.compare a
  obtain ⟨p,hp⟩ := a.roundTrip hf hg ef eg
  obtain ⟨q,hq⟩ := b.roundTrip hg hf eg ef
  exact ⟨f,g,p,q,hf,hg,hp,hq⟩
end Presents

theorem box_identity {A} (a : Derives Γ (.ty A)) : EquivOver Γ (.box plain A) A :=
  (Presents.one (μ := plain) a).equiv (.ordinary a)

theorem box_comp {ν μ A} (a : Derives (Γ.lock (ν ⋆ μ)) (.ty A)) :
    EquivOver Γ (.box ν (.box μ A)) (.box (ν ⋆ μ) A) :=
  (Presents.two a).equiv (.one a)

end RSTT.LICS
