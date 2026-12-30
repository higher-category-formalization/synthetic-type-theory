import LICSModes.Morphisms

/-!
A substitution is dense here if any section of the pulled back family
extends with a judgmental computation rule. Density composes. In the
modal case it follows from let with a weakened motive.
-/
namespace RSTT.LICS
open Mode
variable {l m n : Nat} {Γ : Ctx n} {Δ : Ctx m} {Θ : Ctx l}

structure Dense (Γ : Ctx n) (Δ : Ctx m) (s : Subst m n) : Prop where
  ok : Morph Γ Δ s
  extend : ∀ {B b}, Derives Δ (.ty B) → Derives Γ (.tm b (B.sub s)) →
    ∃ g, Derives Δ (.tm g B) ∧ Derives Γ (.eq (g.sub s) b (B.sub s))

theorem Dense.ident (Γ : Ctx n) : Dense Γ Γ Expr.var := by
  refine ⟨.ident _,?_⟩
  intro B b _ hb
  rw [Expr.sub_id] at hb
  exact ⟨b,hb,by rw [Expr.sub_id,Expr.sub_id]; exact .eqRefl hb⟩

theorem Dense.comp {s : Subst m n} {r : Subst l m}
    (f : Dense Γ Δ s) (g : Dense Δ Θ r) :
    Dense Γ Θ (fun i => (r i).sub s) := by
  refine ⟨.comp f.ok g.ok,?_⟩
  intro B b hB hb
  rw [← Expr.sub_sub] at hb
  obtain ⟨u,hu,eu⟩ := f.extend (hB.sub g.ok.ok) hb
  obtain ⟨v,hv,ev⟩ := g.extend hB hu
  refine ⟨v,hv,?_⟩
  rw [← Expr.sub_sub,← Expr.sub_sub]
  exact .eqTrans (ev.sub f.ok.ok) eu

theorem Expr.insert_branch (B : Expr (n+1)) (μ : Mode) :
    (B.ren (up Fin.succ)).sub (lift (branch μ)) = B.ren (up Fin.succ) := by
  rw [ren_sub,← var_ren]
  congr 1; funext i; cases i using Fin.cases <;> rfl

theorem Expr.close_branch (B : Expr (n+1)) (μ : Mode) :
    (B.ren (up Fin.succ)).sub (single (.intro μ (.var 0))) = B.sub (branch μ) := by
  rw [ren_sub]
  congr 1; funext i; cases i using Fin.cases <;> rfl

namespace Dense
variable {ν μ : Mode} {A : Expr n} {B b : Expr (n+1)}

def recursor (ν μ : Mode) (B b : Expr (n+1)) : Expr (n+1) :=
  .letMod ν μ (B.ren (up Fin.succ)) (.var 0) (b.ren (up Fin.succ))

theorem typed (hA : Derives (Γ.lock (ν ⋆ μ)) (.ty A))
    (hB : Derives (Γ.snoc ν (.box μ A)) (.ty B))
    (hb : Derives (Γ.snoc (ν ⋆ μ) A) (.tm b (B.sub (branch μ)))) :
    Derives (Γ.snoc ν (.box μ A)) (.tm (recursor ν μ B b) B) := by
  have w := RenOK.wk Γ ν (.box μ A)
  have a := hA.ren (w.lock _)
  have c := hB.ren (w.up _ _)
  have d := hb.ren (w.up _ _)
  simp only [Judg.ren,motive_ren] at d
  simp only [Judg.ren,Expr.ren] at c
  have r := Derives.letMod a c d (.last (Mode.refl ν) _ _)
  rw [Expr.eta_domain] at r
  exact r

theorem beta (hA : Derives (Γ.lock (ν ⋆ μ)) (.ty A))
    (hB : Derives (Γ.snoc ν (.box μ A)) (.ty B))
    (hb : Derives (Γ.snoc (ν ⋆ μ) A) (.tm b (B.sub (branch μ)))) :
    Derives (Γ.snoc (ν ⋆ μ) A)
      (.eq ((recursor ν μ B b).sub (branch μ)) b (B.sub (branch μ))) := by
  have w := RenOK.wk Γ (ν ⋆ μ) A
  have a := hA.ren (w.lock _)
  have c := hB.ren (w.up _ _)
  have d := hb.ren (w.up _ _)
  simp only [Judg.ren,motive_ren] at d
  simp only [Judg.ren,Expr.ren] at c
  have r := Derives.letBeta a c d (.last (Mode.refl _) _ _)
  rw [Expr.eta_domain,Expr.close_branch] at r
  simp only [recursor,Expr.sub,Expr.insert_branch]
  exact r

theorem modal (hA : Derives (Γ.lock (ν ⋆ μ)) (.ty A)) :
    Dense (Γ.snoc (ν ⋆ μ) A) (Γ.snoc ν (.box μ A)) (branch μ) :=
  ⟨.branch _ _ _ _,fun hB hb => ⟨_,typed hA hB hb,beta hA hB hb⟩⟩

end Dense

theorem Derives.pathWitness {A x y} (a : Derives Γ (.ty A)) (x' : Derives Γ (.tm x A))
    (e : Derives Γ (.eq x y A)) : Derives Γ (.tm (.refl x) (.path A x y)) := by
  have c := Derives.tyCong (μ := plain) e (a.second x')
  simp only [Ctx.second,Expr.sub,Expr.drop_single] at c
  exact .conv (.refl a x') c

theorem Dense.unique {s : Subst m n} (f : Dense Γ Δ s) {A x y}
    (a : Derives Δ (.ty A)) (t : Derives Δ (.tm x A)) (u : Derives Δ (.tm y A))
    (e : Derives Γ (.eq (x.sub s) (y.sub s) (A.sub s))) :
    ∃ p, Derives Δ (.tm p (.path A x y)) := by
  obtain ⟨p,hp,_⟩ := f.extend (.path a t u)
    (.pathWitness (a.sub f.ok.ok) (t.sub f.ok.ok) e)
  exact ⟨p,hp⟩

end RSTT.LICS
