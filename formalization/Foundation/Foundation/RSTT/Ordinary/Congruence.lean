import Foundation.RSTT.Ordinary.Families

/-!
Congruence of ordinary substitution. First prove that every type
formation yields a Family and every typing respects related tuples.
Then discharge the fiber comparisons of dependent congruence and β.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S}

variable {n m k l : Nat} {B U : Base T n} {Γ : Ctx S n m} {Θ : Ctx S n l} {Ω : Ctx S n k}
  {σ τ : TSub S n m l} {μ ν : TSub S n l k} {A C : Ty S n m} {a b : Tm S n m}
  {P Q : Ty S n (m+1)}

/-- Hold the outer tuple fixed and vary its final argument. -/
def Family.atArgs {x y : Tm S n l} (p : Family B (Γ.snoc A) P)
    (h : Related B Γ U Θ σ τ) (e : Derivation U Θ (.eq x y (A.sub σ))) :
    Derivation U Θ (.te ((P.sub (TSub.lift σ)).sub (TSub.one x))
      ((P.sub (TSub.lift σ)).sub (TSub.one y))) := by
  let f := e.regular.out.1
  let w := h.left.target
  let g := h.left.lift (A := A) (.snoc w f) (.tyRefl f)
  let s := Related.single w e
  rw [Ty.sub_comp, Ty.sub_comp]
  refine p.compare ⟨h.faces, g.compose s.faces s.left, g.compose s.faces s.right, ?_⟩
  intro i
  cases i using Fin.cases with
  | zero =>
    change Derivation _ _ (.eq x y ((A.sub TSub.shift).sub _))
    rw [Ty.sub_comp]
    have z : TSub.comp TSub.shift (TSub.comp (TSub.lift σ) (TSub.one x)) = σ := by
      funext j
      change ((σ j).ren Fin.succ).sub (TSub.one x) = _
      rw [Tm.ren_sub]
      exact (σ j).sub_id
    rw [z]
    exact e
  | succ i =>
    have t := (g.compose s.faces s.left).vars i.succ
    change Derivation _ _ (.tm (((σ i).ren Fin.succ).sub (TSub.one x)) _) at t
    change Derivation _ _ (.eq (((σ i).ren Fin.succ).sub (TSub.one x))
      (((σ i).ren Fin.succ).sub (TSub.one y)) _)
    rw [Tm.ren_sub] at t
    rw [Tm.ren_sub, Tm.ren_sub]
    exact .refl t

def Natural (B : Base T n) (Γ : Ctx S n m) : Judgment S n m → Type
  | .ctx => ∀ i, Family B Γ (Γ.lookup i)
  | .ty A => Family B Γ A
  | .tm a A => Family B Γ A × Respects B Γ a A
  | .eq .. | .te .. => Unit

set_option maxHeartbeats 3000000 in
def Derivation.natural {n m : Nat} {B : Base T n} {Γ : Ctx S n m} {z : Judgment S n m}
    (d : Derivation B Γ z) : Natural B Γ z :=
  match z, d with
  | .eq .., _ | .te .., _ => ()
  | _, .nil _ => fun i => Fin.elim0 i
  | _, .snoc w a =>
    let g := Stable.shift (.snoc w a)
    fun i => Fin.cases (a.natural.subst g) (fun j => (w.natural j).subst g) i
  | _, .unitF w => .unit w
  | _, .symbolF a w p v => by
    let d := Derivation.symbolF a w p v
    refine .symbol d ?_
    intro l U Θ σ τ h
    refine .symbolEq a (h.lhs d) (h.rhs d) (.refl ?_) (fun j => ?_)
    · simpa only [PSub.comp_id] using p.comp h.faces.map
    · have q := (v j).natural.2 h
      simp only [inputType, Ty.sub_comp] at q
      exact q
  | _, .pathF c x y =>
    .path (.pathF c x y) (fun h =>
      .pathEq (c.natural.compare h) (x.natural.2 h) (y.natural.2 h))
  | _, .piF a p => .pi a.natural p.natural
  | _, .sigmaF a p => .sigma a.natural p.natural
  | _, .extF j w c a =>
    .ext (.extF j w c a) (fun h =>
      .extEq j h.left.target (c.natural.compare (h.over _)) (a.natural.2 (h.over _)))
  | _, .extIntro j w c a b r =>
    ⟨.ext (.extF j w c a) (fun h =>
       .extEq j h.left.target (c.natural.compare (h.over _)) (a.natural.2 (h.over _))),
     fun h => .extLamEq j h.left.target ((h.over _).lhs c) ((h.over _).lhs a)
       (b.natural.2 (h.over _)) ((h.over _).lhs r)⟩
  | _, .evalAt f hs u c =>
    ⟨c.natural, by
      intro l U Θ σ τ h
      rw [Ty.point_sub]
      exact .evalEq (f.natural.2 h) (h.faces.cube ▸ hs) (h.faces.holds u)⟩
  | _, .var w i => ⟨w.natural i, fun h => h.vars i⟩
  | _, .unit w => ⟨.unit w, fun h => .refl (.unit h.left.target)⟩
  | _, .idElim r x d =>
    ⟨r.natural, by
      intro l U Θ σ τ h
      have e := r.natural.compare h
      have f := d.natural.1.compare h
      have b := d.natural.2 h
      simp only [Ty.atPath_sub, Ty.jType_sub, Tm.sub] at e f b ⊢
      exact .jEq e (x.natural.1.compare h) (x.natural.2 h) f b⟩
  | _, .introId x =>
    let r := x.natural
    ⟨.path (.pathF r.1.form x x) (fun h => .pathEq (r.1.compare h) (r.2 h) (r.2 h)),
      fun h => .reflEq (r.2 h)⟩
  | _, .lam a b =>
    let g := a.natural
    let r := b.natural
    ⟨.pi g r.1, fun h => .lamEq (h.lhs a) (r.2 (h.lift (g.compare h)))⟩
  | _, .app f x =>
    let r := f.natural
    let p := r.1.piParts.2
    let t := x.natural
    ⟨p.subst (.one x t.2), by
      intro l U Θ σ τ h
      rw [Ty.inst_sub]
      exact .appEq (r.2 h) (t.2 h) (p.atArgs h (t.2 h))⟩
  | _, .pair a p x y =>
    let g := p.natural
    ⟨.sigma a.natural g, by
      intro l U Θ σ τ h
      have t := y.natural.2 h
      rw [Ty.inst_sub] at t
      let e := x.natural.2 h
      exact .pairEq (h.lhs a) (h.lift (a.natural.compare h) |>.lhs p) e t (g.atArgs h e)⟩
  | _, .fst w =>
    let r := w.natural
    ⟨r.1.sigmaParts.1, fun h => .fstEq (r.2 h)⟩
  | _, .snd w =>
    let r := w.natural
    let p := r.1.sigmaParts.2
    ⟨p.subst (.one (.fst w) (fun h => .fstEq (r.2 h))), by
      intro l U Θ σ τ h
      rw [Ty.inst_sub]
      exact .sndEq (r.2 h) (p.atArgs h (.fstEq (r.2 h)))⟩
  | _, .conv x e =>
    let r := x.natural
    ⟨e.familyEquiv.1 r.1, fun h => .eqConv (r.2 h) (h.lhs e)⟩
  | _, .abort u c =>
    ⟨c.natural, fun h => .refl (.abort (h.faces.holds u) (h.lhs c))⟩
  | _, .glue u c x y e =>
    let g := c.natural
    ⟨g, fun h =>
      let o := h.add (overlapForm u)
      .glueEq (h.faces.holds u) (h.lhs c) (x.natural.2 (h.add (leftForm u)))
        (y.natural.2 (h.add (rightForm u))) (o.lhs e)
        (.eqConv (o.rhs e) (.tySym ((g.compare h).addHyp h.left.target
          (h.faces.form (overlapForm u)))))⟩

def Derivation.fiberEq (p : Derivation B (Γ.snoc A) (.ty P)) (e : Derivation B Γ (.eq a b A)) :
    Derivation B Γ (.te (P.sub (TSub.one a)) (P.sub (TSub.one b))) :=
  p.natural.compare (.single e.regular.ctx e)

/-- Unconditional dependent second projection computation. -/
def Derivation.sndBetaOf (p : Derivation B (Γ.snoc A) (.ty P))
    (x : Derivation B Γ (.tm a A)) (y : Derivation B Γ (.tm b (P.sub (TSub.one a)))) :
    Derivation B Γ (.eq (.snd (.pair a b)) b (P.sub (TSub.one a))) :=
  let f := x.regular.out
  .sndBeta f p x y (p.fiberEq (.fstBeta f p x y))

end RSTT.Ordinary
