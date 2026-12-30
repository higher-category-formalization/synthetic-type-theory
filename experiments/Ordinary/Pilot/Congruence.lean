import Pilot.Families

/-!
Congruence of ordinary substitution. First prove that every type
formation yields a Family and every typing respects related tuples.
Then discharge the fiber comparisons of dependent congruence and β.
-/
open RSTT RSTT.Simplicial
namespace Pilot

variable {n m k l : Nat} {B U : Base n} {Γ : Ctx n m} {Θ : Ctx n l} {Ω : Ctx n k}
  {σ τ : Sub n m l} {μ ν : Sub n l k} {A C : Ty n m} {a b : Tm n m}
  {P Q : Ty n (m+1)}

/-- Hold the outer tuple fixed and vary its final argument. -/
def Family.atArgs {x y : Tm n l} (p : Family B (Γ.snoc A) P)
    (h : Related B Γ U Θ σ τ) (e : D U Θ (.eq x y (A.sub σ))) :
    D U Θ (.te ((P.sub (Sub.lift σ)).sub (Sub.one x))
      ((P.sub (Sub.lift σ)).sub (Sub.one y))) := by
  let f := e.regular.out.1
  let w := h.left.target
  let g := h.left.lift (A := A) (.snoc w f) (.tyRefl f)
  let s := Related.single w e
  rw [Ty.sub_comp, Ty.sub_comp]
  refine p.compare ⟨h.faces, g.compose s.faces s.left, g.compose s.faces s.right, ?_⟩
  intro i
  cases i using Fin.cases with
  | zero =>
    change D _ _ (.eq x y ((A.sub Sub.shift).sub _))
    rw [Ty.sub_comp]
    have z : Sub.comp Sub.shift (Sub.comp (Sub.lift σ) (Sub.one x)) = σ := by
      funext j
      change ((σ j).ren Fin.succ).sub (Sub.one x) = _
      rw [Tm.ren_sub]
      exact (σ j).sub_id
    rw [z]
    exact e
  | succ i =>
    have t := (g.compose s.faces s.left).vars i.succ
    change D _ _ (.tm (((σ i).ren Fin.succ).sub (Sub.one x)) _) at t
    change D _ _ (.eq (((σ i).ren Fin.succ).sub (Sub.one x))
      (((σ i).ren Fin.succ).sub (Sub.one y)) _)
    rw [Tm.ren_sub] at t
    rw [Tm.ren_sub, Tm.ren_sub]
    exact .refl t

def Natural (B : Base n) (Γ : Ctx n m) : J n m → Type
  | .ctx => ∀ i, Family B Γ (Γ.lookup i)
  | .ty A => Family B Γ A
  | .tm a A => Family B Γ A × Respects B Γ a A
  | .eq .. | .te .. => Unit

set_option maxHeartbeats 800000 in
def D.natural {n m : Nat} {B : Base n} {Γ : Ctx n m} {z : J n m}
    (d : D B Γ z) : Natural B Γ z :=
  match z, d with
  | .eq .., _ | .te .., _ => ()
  | _, .nil _ => fun i => Fin.elim0 i
  | _, .snoc w a =>
    let g := Stable.shift (.snoc w a)
    fun i => Fin.cases (a.natural.subst g) (fun j => (w.natural j).subst g) i
  | _, .unitF w => .unit w
  | _, .pathF c x y =>
    .path (.pathF c x y) (fun h =>
      .pathEq (c.natural.compare h) (x.natural.2 h) (y.natural.2 h))
  | _, .piF a p => .pi a.natural p.natural
  | _, .sigmaF a p => .sigma a.natural p.natural
  | _, .var w i => ⟨w.natural i, fun h => h.vars i⟩
  | _, .unit w => ⟨.unit w, fun h => .refl (.unit h.left.target)⟩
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

def D.fiberEq (p : D B (Γ.snoc A) (.ty P)) (e : D B Γ (.eq a b A)) :
    D B Γ (.te (P.sub (Sub.one a)) (P.sub (Sub.one b))) :=
  p.natural.compare (.single e.regular.ctx e)

/-- Unconditional dependent second projection computation. -/
def D.sndBetaOf (p : D B (Γ.snoc A) (.ty P))
    (x : D B Γ (.tm a A)) (y : D B Γ (.tm b (P.sub (Sub.one a)))) :
    D B Γ (.eq (.snd (.pair a b)) b (P.sub (Sub.one a))) :=
  let f := x.regular.out
  .sndBeta f p x y (p.fiberEq (.fstBeta f p x y))

end Pilot
