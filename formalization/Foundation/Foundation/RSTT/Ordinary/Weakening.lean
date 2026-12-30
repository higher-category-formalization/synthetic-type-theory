import Foundation.RSTT.Ordinary.BaseChange

/-!
Insert an independent older context. In (2.2) weaken that context
along the fresh point, then cancel the weakening on specialization.
In (*) the prefix commutes with the single substitution under its tail.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S}

variable {l : Nat}

theorem Tm.shift_front {n m : Nat} (t : Tm S n m) :
    (t.sub TSub.shift).sub (front l) = (t.sub (front l)).sub TSub.shift := by
  rw [← front_lift (m := m), Tm.shift_sub]

set_option maxHeartbeats 800000 in
/-- Insert Θ to the left of Γ. The variables of Γ retain their indices. -/
def Derivation.prepend {n m : Nat} {B : Base T n} {Γ : Ctx S n m} {z : Judgment S n m}
    {Θ : Ctx S n l} (d : Derivation B Γ z) (w0 : Derivation B Θ .ctx) :
    Derivation B (Ctx.pre Θ Γ) (z.sub (front l)) :=
  match d with
  | .nil _ => w0
  | .snoc w a => .snoc (w.prepend w0) (a.prepend w0)
  | .var w x => by
    have t := Derivation.var (w.prepend w0) (idx l x)
    rw [Ctx.pre_lookup] at t
    exact t
  | .unitF w => .unitF (w.prepend w0)
  | .symbolF a w p v => by
    refine .symbolF a (w.prepend w0) p (fun j => ?_)
    have q := (v j).prepend w0
    simp only [Judgment.sub, inputType, Ty.sub_comp] at q
    exact q
  | .symbolEq a x y e f => by
    refine .symbolEq a (x.prepend w0) (y.prepend w0) e (fun j => ?_)
    have q := (f j).prepend w0
    simp only [Judgment.sub, inputType, Ty.sub_comp] at q
    exact q
  | .pathF c x y => .pathF (c.prepend w0) (x.prepend w0) (y.prepend w0)
  | .piF a p => by
    simp only [Judgment.sub, Ty.sub, front_lift]
    exact .piF (a.prepend w0) (p.prepend w0)
  | .sigmaF a p => by
    simp only [Judgment.sub, Ty.sub, front_lift]
    exact .sigmaF (a.prepend w0) (p.prepend w0)
  | .lam a b => by
    simp only [Judgment.sub, Ty.sub, Tm.sub, front_lift]
    exact .lam (a.prepend w0) (b.prepend w0)
  | .app f x => by
    simp only [Judgment.sub, Tm.sub, Ty.inst_sub]
    exact .app (f.prepend w0) (x.prepend w0)
  | .pair a p x y => by
    have y1 := y.prepend w0
    simp only [Judgment.sub, Ty.inst_sub, front_lift] at y1
    simp only [Judgment.sub, Ty.sub, Tm.sub, front_lift]
    exact .pair (a.prepend w0) (p.prepend w0) (x.prepend w0) y1
  | .fst w => .fst (w.prepend w0)
  | .snd w => by
    simp only [Judgment.sub, Tm.sub, Ty.inst_sub]
    exact .snd (w.prepend w0)
  | .piEq a e g => by
    simp only [Judgment.sub, Ty.sub, front_lift]
    exact .piEq (a.prepend w0) (e.prepend w0) (g.prepend w0)
  | .sigmaEq a e g => by
    simp only [Judgment.sub, Ty.sub, front_lift]
    exact .sigmaEq (a.prepend w0) (e.prepend w0) (g.prepend w0)
  | .reflEq e => .reflEq (e.prepend w0)
  | .lamEq a b => by
    simp only [Judgment.sub, Ty.sub, Tm.sub, front_lift]
    exact .lamEq (a.prepend w0) (b.prepend w0)
  | .appEq e x h => by
    have h1 := h.prepend w0
    simp only [Judgment.sub, Ty.inst_sub] at h1
    simp only [Judgment.sub, Tm.sub, Ty.inst_sub]
    exact .appEq (e.prepend w0) (x.prepend w0) h1
  | .pairEq a p x y h => by
    have y1 := y.prepend w0
    simp only [Judgment.sub, Ty.inst_sub, front_lift] at y1
    have h1 := h.prepend w0
    simp only [Judgment.sub, Ty.inst_sub, front_lift] at h1
    simp only [Judgment.sub, Ty.sub, Tm.sub, front_lift]
    exact .pairEq (a.prepend w0) (p.prepend w0) (x.prepend w0) y1 h1
  | .fstEq e => .fstEq (e.prepend w0)
  | .sndEq e h => by
    have h1 := h.prepend w0
    simp only [Judgment.sub, Ty.inst_sub] at h1
    simp only [Judgment.sub, Tm.sub, Ty.inst_sub]
    exact .sndEq (e.prepend w0) h1
  | .piBeta a b x => by
    simp only [Judgment.sub, Tm.sub, Ty.inst_sub, Tm.inst_sub, front_lift]
    exact .piBeta (a.prepend w0) (b.prepend w0) (x.prepend w0)
  | .piEta f => by
    simp only [Judgment.sub, Ty.sub, Tm.sub, Tm.shift_front, front_lift]
    have f1 := f.prepend w0
    simp only [Judgment.sub, Ty.sub, front_lift] at f1
    exact .piEta f1
  | .fstBeta a p x y => by
    have y1 := y.prepend w0
    simp only [Judgment.sub, Ty.inst_sub, front_lift] at y1
    simp only [Judgment.sub, Tm.sub]
    exact .fstBeta (a.prepend w0) (p.prepend w0) (x.prepend w0) y1
  | .sndBeta a p x y h => by
    have y1 := y.prepend w0
    simp only [Judgment.sub, Ty.inst_sub, front_lift] at y1
    have h1 := h.prepend w0
    simp only [Judgment.sub, Ty.inst_sub, front_lift] at h1
    simp only [Judgment.sub, Tm.sub, Ty.inst_sub, front_lift]
    exact .sndBeta (a.prepend w0) (p.prepend w0) (x.prepend w0) y1 h1
  | .sigmaEta w => .sigmaEta (w.prepend w0)
  | .unit w => .unit (w.prepend w0)
  | .idElim r x d => by
    have r₁ := r.prepend w0
    have d₁ := d.prepend w0
    simp only [Judgment.sub, Tm.sub, Ty.jType_sub, Ty.atPath_sub, front_lift] at r₁ d₁ ⊢
    exact .idElim r₁ (x.prepend w0) d₁
  | .jBeta r x d => by
    have r₁ := r.prepend w0
    have d₁ := d.prepend w0
    simp only [Judgment.sub, Tm.sub, Ty.jType_sub, Ty.atPath_sub, front_lift] at r₁ d₁ ⊢
    exact .jBeta r₁ (x.prepend w0) d₁
  | .jEq r e x f d => by
    have r₁ := r.prepend w0
    have f₁ := f.prepend w0
    have d₁ := d.prepend w0
    simp only [Judgment.sub, Tm.sub, Ty.jType_sub, Ty.atPath_sub, front_lift] at r₁ f₁ d₁ ⊢
    exact .jEq r₁ (e.prepend w0) (x.prepend w0) f₁ d₁
  | .introId x => .introId (x.prepend w0)
  | .conv x e => .conv (x.prepend w0) (e.prepend w0)
  | .tyRefl x => .tyRefl (x.prepend w0)
  | .tySym e => .tySym (e.prepend w0)
  | .tyTrans e g => .tyTrans (e.prepend w0) (g.prepend w0)
  | .pathEq e f g => .pathEq (e.prepend w0) (f.prepend w0) (g.prepend w0)
  | .refl x => .refl (x.prepend w0)
  | .sym e => .sym (e.prepend w0)
  | .trans e g => .trans (e.prepend w0) (g.prepend w0)
  | .eqConv e h => .eqConv (e.prepend w0) (h.prepend w0)
  | .abort u x => .abort u (x.prepend w0)
  | .abortEq u x => .abortEq u (x.prepend w0)
  | .glue u c x y e =>
    .glue u (c.prepend w0)
      (x.prepend (w0.weaker (leftForm u)))
      (y.prepend (w0.weaker (rightForm u)))
      (e.prepend (w0.weaker (overlapForm u)))
  | .betaL v u c x y e =>
    .betaL v u (c.prepend w0)
      (x.prepend (w0.weaker (leftForm u)))
      (y.prepend (w0.weaker (rightForm u)))
      (e.prepend (w0.weaker (overlapForm u)))
  | .betaR v u c x y e =>
    .betaR v u (c.prepend w0)
      (x.prepend (w0.weaker (leftForm u)))
      (y.prepend (w0.weaker (rightForm u)))
      (e.prepend (w0.weaker (overlapForm u)))
  | .eta u x => .eta u (x.prepend w0)
  | .glueEq u c x y e g =>
    .glueEq u (c.prepend w0)
      (x.prepend (w0.weaker (leftForm u)))
      (y.prepend (w0.weaker (rightForm u)))
      (e.prepend (w0.weaker (overlapForm u)))
      (g.prepend (w0.weaker (overlapForm u)))
  | .extF j w c a => by
    have c' := c.prepend (w0.rebase (.enter w0.wf _))
    have a' := a.prepend (w0.rebase (.enter w0.wf _))
    simp only [← Ctx.pre_ps] at c' a'
    exact .extF j (w.prepend w0) c' a'
  | .extIntro j w c a b r => by
    have c' := c.prepend (w0.rebase (.enter w0.wf _))
    have a' := a.prepend (w0.rebase (.enter w0.wf _))
    have b' := b.prepend (w0.rebase (.enter w0.wf _))
    have r' := r.prepend (w0.rebase (.enter w0.wf _))
    simp only [← Ctx.pre_ps] at c' a' b' r'
    exact .extIntro j (w.prepend w0) c' a' b' r'
  | .extEq j w c a => by
    have c' := c.prepend (w0.rebase (.enter w0.wf _))
    have a' := a.prepend (w0.rebase (.enter w0.wf _))
    simp only [← Ctx.pre_ps] at c' a'
    exact .extEq j (w.prepend w0) c' a'
  | .extLamEq j w c a b r => by
    have c' := c.prepend (w0.rebase (.enter w0.wf _))
    have a' := a.prepend (w0.rebase (.enter w0.wf _))
    have b' := b.prepend (w0.rebase (.enter w0.wf _))
    have r' := r.prepend (w0.rebase (.enter w0.wf _))
    simp only [← Ctx.pre_ps] at c' a' b' r'
    exact .extLamEq j (w.prepend w0) c' a' b' r'
  | .extBeta j w c a b r hs u => by
    simp only [Judgment.sub, Tm.sub, Tm.point_sub, Ty.point_sub]
    have c' := c.prepend (w0.rebase (.enter w0.wf _))
    have a' := a.prepend (w0.rebase (.enter w0.wf _))
    have b' := b.prepend (w0.rebase (.enter w0.wf _))
    have r' := r.prepend (w0.rebase (.enter w0.wf _))
    simp only [← Ctx.pre_ps] at c' a' b' r'
    exact .extBeta j (w.prepend w0) c' a' b' r' hs u
  | .evalAt a hs u c => by
    have h := c.prepend w0
    simp only [Judgment.sub, Ty.point_sub] at h
    simp only [Judgment.sub, Tm.sub, Ty.point_sub]
    exact .evalAt (a.prepend w0) hs u h
  | .boundary a hs u => by
    simp only [Judgment.sub, Tm.sub, Tm.point_sub, Ty.point_sub]
    exact .boundary (a.prepend w0) hs u
  | .evalEq a hs u => by
    simp only [Judgment.sub, Tm.sub, Ty.point_sub]
    exact .evalEq (a.prepend w0) hs u
  | .extEta a => by
    simp only [Judgment.sub, Tm.sub, ← Tm.mixed]
    exact .extEta (a.prepend w0)
  | .point hs ht e a => by
    have u := a.prepend (w0.rebase (.weaken w0.wf _))
    have h := Derivation.point hs ht e u
    simp only [Ctx.pre_ps, Ctx.ps_comp, PSub.weaken_single, Ctx.ps_id, Tm.mixed,
      Ty.mixed] at h
    exact h
  | .pointOn hs ht u v e a => by
    have t := a.prepend (w0.rebase (.enter w0.wf _))
    have h := Derivation.pointOn hs ht u v e t
    simp only [Ctx.pre_ps, Ctx.ps_comp, PSub.weaken_single, Ctx.ps_id, Tm.mixed,
      Ty.mixed] at h
    exact h
  | .star a tail e => by
    obtain ⟨g, t, ⟨sq⟩⟩ := tail.pre Θ (.one l _)
    have h := Derivation.star (a.prepend w0) t (e.prepend w0)
    simp only [Judgment.sub, Tm.sub_comp, Ty.sub_comp] at h ⊢
    unfold Square at sq
    rw [sq] at h
    exact h

end RSTT.Ordinary
