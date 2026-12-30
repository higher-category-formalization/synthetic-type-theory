import Pilot.Rules

/-!
A change of base maps points and supplies entailments for the old
hypotheses. Both cut and point substitution are special cases.
-/
open RSTT RSTT.Simplicial
namespace Pilot

variable {n m k : Nat} {B : Base n} {U : Base k} {ρ : Points n k}
  {Γ : Ctx n m} {p q : Tope sig n}

theorem leftForm (u : Holds B (.disj p q)) : Form B.cube p := u.regular.2.disj_sides.1
theorem rightForm (u : Holds B (.disj p q)) : Form B.cube q := u.regular.2.disj_sides.2
theorem overlapForm (u : Holds B (.disj p q)) : Form B.cube (.conj p q) :=
  .conj (leftForm u) (rightForm u)

structure MapB (B : Base n) (U : Base k) (ρ : Points n k) : Prop where
  typed : TypedSub B.cube U.cube ρ
  wf : WF U.cube U.faces
  faces : ∀ p ∈ B.faces, Holds U (p.subst ρ)

namespace MapB
theorem holds (h : MapB B U ρ) (d : Holds B p) : Holds U (p.subst ρ) := by
  refine (d.subst h.typed).bind h.wf ?_
  intro q i
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp i
  exact h.faces r hr

theorem add (h : MapB B U ρ) (hp : Form B.cube p) :
    MapB (B.add p) (U.add (p.subst ρ)) ρ := by
  have f := hp.subst h.typed
  refine ⟨h.typed, h.wf.cons f, ?_⟩
  intro r i
  rcases List.mem_cons.mp i with rfl | j
  · exact Entails.hyp (h.wf.cons f) (.head _)
  · exact (h.faces r j).weaken f

theorem up (h : MapB B U ρ) (I : Cube sig) :
    MapB (B.up I) (U.up I) (.lift ρ) := by
  refine ⟨h.typed.lift I, h.wf.subst (.weaken _ I), ?_⟩
  intro r i
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp i
  rw [Tope.subst_comp, PSub.weaken_lift, ← Tope.subst_comp]
  exact (h.faces a ha).subst (.weaken U.cube I)

theorem weaken (h : WF B.cube B.faces) (I : Cube sig) :
    MapB B (B.up I) .weaken := by
  refine ⟨.weaken _ I, h.subst (.weaken _ I), ?_⟩
  exact fun _ j => (Entails.hyp (T := theory) h j).subst (.weaken _ I)

theorem single {I : Cube sig} {s : Point sig n} (h : WF B.cube B.faces) (hs : Typed B.cube s I) :
    MapB (B.up I) B (.single s) := by
  refine ⟨.single hs, h, ?_⟩
  intro r i
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp i
  rw [Tope.subst_comp, PSub.weaken_single, Tope.subst_id]
  exact Entails.hyp h ha

end MapB

def D.rebase {n m k : Nat} {B : Base n} {Γ : Ctx n m} {z : J n m}
    {U : Base k} {ρ : Points n k} (d : D B Γ z) (hmap : MapB B U ρ) :
    D U (Γ.ps ρ) (z.ps ρ) :=
  match d with
  | .nil _ => .nil hmap.wf
  | .snoc w a => .snoc (w.rebase hmap) (a.rebase hmap)
  | .var w i => by
    simp only [J.ps, Tm.ps, ← Ctx.lookup_ps]
    exact .var (w.rebase hmap) i
  | .unitF w => .unitF (w.rebase hmap)
  | .pathF c x y => .pathF (c.rebase hmap) (x.rebase hmap) (y.rebase hmap)
  | .piF a p => .piF (a.rebase hmap) (p.rebase hmap)
  | .sigmaF a p => .sigmaF (a.rebase hmap) (p.rebase hmap)
  | .lam a b => .lam (a.rebase hmap) (b.rebase hmap)
  | .app f x => by
    simp only [J.ps, Ty.mixed, Sub.ps_one, Tm.ps]
    exact .app (f.rebase hmap) (x.rebase hmap)
  | .pair a p x y => by
    have y1 := y.rebase hmap
    simp only [J.ps, Ty.mixed, Sub.ps_one] at y1
    exact .pair (a.rebase hmap) (p.rebase hmap) (x.rebase hmap) y1
  | .fst w => .fst (w.rebase hmap)
  | .snd w => by
    simp only [J.ps, Ty.mixed, Sub.ps_one, Tm.ps]
    exact .snd (w.rebase hmap)
  | .piEq a e g => .piEq (a.rebase hmap) (e.rebase hmap) (g.rebase hmap)
  | .sigmaEq a e g => .sigmaEq (a.rebase hmap) (e.rebase hmap) (g.rebase hmap)
  | .reflEq e => .reflEq (e.rebase hmap)
  | .lamEq a b => .lamEq (a.rebase hmap) (b.rebase hmap)
  | .appEq e x h => by
    have h1 := h.rebase hmap
    simp only [J.ps, Ty.mixed, Sub.ps_one] at h1
    simp only [J.ps, Ty.mixed, Sub.ps_one, Tm.ps]
    exact .appEq (e.rebase hmap) (x.rebase hmap) h1
  | .pairEq a p x y h => by
    have y1 := y.rebase hmap
    simp only [J.ps, Ty.mixed, Sub.ps_one] at y1
    have h1 := h.rebase hmap
    simp only [J.ps, Ty.mixed, Sub.ps_one] at h1
    exact .pairEq (a.rebase hmap) (p.rebase hmap) (x.rebase hmap) y1 h1
  | .fstEq e => .fstEq (e.rebase hmap)
  | .sndEq e h => by
    have h1 := h.rebase hmap
    simp only [J.ps, Ty.mixed, Sub.ps_one] at h1
    simp only [J.ps, Ty.mixed, Sub.ps_one, Tm.ps]
    exact .sndEq (e.rebase hmap) h1
  | .piBeta a b x => by
    simp only [J.ps, Ty.mixed, Tm.mixed, Sub.ps_one, Tm.ps]
    exact .piBeta (a.rebase hmap) (b.rebase hmap) (x.rebase hmap)
  | .piEta f => by
    simp only [J.ps, Tm.mixed, Tm.ps]
    exact .piEta (f.rebase hmap)
  | .fstBeta a p x y => by
    have y1 := y.rebase hmap
    simp only [J.ps, Ty.mixed, Sub.ps_one] at y1
    exact .fstBeta (a.rebase hmap) (p.rebase hmap) (x.rebase hmap) y1
  | .sndBeta a p x y h => by
    have y1 := y.rebase hmap
    simp only [J.ps, Ty.mixed, Sub.ps_one] at y1
    have h1 := h.rebase hmap
    simp only [J.ps, Ty.mixed, Sub.ps_one] at h1
    simp only [J.ps, Ty.mixed, Sub.ps_one, Tm.ps]
    exact .sndBeta (a.rebase hmap) (p.rebase hmap) (x.rebase hmap) y1 h1
  | .sigmaEta w => .sigmaEta (w.rebase hmap)
  | .unit w => .unit (w.rebase hmap)
  | .introId x => .introId (x.rebase hmap)
  | .conv x e => .conv (x.rebase hmap) (e.rebase hmap)
  | .tyRefl x => .tyRefl (x.rebase hmap)
  | .tySym e => .tySym (e.rebase hmap)
  | .tyTrans e g => .tyTrans (e.rebase hmap) (g.rebase hmap)
  | .pathEq e f g => .pathEq (e.rebase hmap) (f.rebase hmap) (g.rebase hmap)
  | .refl x => .refl (x.rebase hmap)
  | .sym e => .sym (e.rebase hmap)
  | .trans e g => .trans (e.rebase hmap) (g.rebase hmap)
  | .eqConv e h => .eqConv (e.rebase hmap) (h.rebase hmap)
  | .abort u x => .abort (hmap.holds u) (x.rebase hmap)
  | .abortEq u x => .abortEq (hmap.holds u) (x.rebase hmap)
  | .glue u c x y e =>
    .glue (hmap.holds u) (c.rebase hmap)
      (x.rebase (hmap.add (leftForm u)))
      (y.rebase (hmap.add (rightForm u)))
      (e.rebase (hmap.add (overlapForm u)))
  | .betaL v u c x y e =>
    .betaL (hmap.holds v) (hmap.holds u) (c.rebase hmap)
      (x.rebase (hmap.add (leftForm u)))
      (y.rebase (hmap.add (rightForm u)))
      (e.rebase (hmap.add (overlapForm u)))
  | .betaR v u c x y e =>
    .betaR (hmap.holds v) (hmap.holds u) (c.rebase hmap)
      (x.rebase (hmap.add (leftForm u)))
      (y.rebase (hmap.add (rightForm u)))
      (e.rebase (hmap.add (overlapForm u)))
  | .eta u x => .eta (hmap.holds u) (x.rebase hmap)
  | .glueEq u c x y e g =>
    .glueEq (hmap.holds u) (c.rebase hmap)
      (x.rebase (hmap.add (leftForm u)))
      (y.rebase (hmap.add (rightForm u)))
      (e.rebase (hmap.add (overlapForm u)))
      (g.rebase (hmap.add (overlapForm u)))
  | .point hs ht e a => by
    simp only [J.ps, Ctx.ps_comp, Ty.ps_comp, Tm.ps_comp, ← PSub.lift_single]
    simp only [← Ctx.ps_comp, ← Ty.ps_comp, ← Tm.ps_comp]
    exact .point (hs.subst hmap.typed) (ht.subst hmap.typed) (hmap.holds e)
      (a.rebase (hmap.up _))
  | .star a tail e => by
    have t := tail.ps ρ
    rw [Ctx.ps, Sub.ps_one] at t
    simp only [J.ps, Ty.mixed, Tm.mixed]
    exact .star (a.rebase hmap) t (e.rebase hmap)

@[simp] theorem J.ps_id (z : J n m) : z.ps Point.var = z := by
  cases z <;> simp [ps]

def D.changeFaces {z : J n m} (d : D B Γ z) {Ψ : TopeCtx sig n} (h : WF B.cube Ψ)
    (f : ∀ q ∈ B.faces, Entails theory B.cube Ψ q) : D ⟨B.cube, Ψ⟩ Γ z := by
  have a := d.rebase (U := ⟨B.cube, Ψ⟩) (ρ := Point.var)
    ⟨.id _, h, fun q i => by rw [Tope.subst_id]; exact f q i⟩
  rw [Ctx.ps_id, J.ps_id] at a
  exact a

theorem D.wf {n m : Nat} {B : Base n} {Γ : Ctx n m} :
    D B Γ .ctx → WF B.cube B.faces
  | .nil h => h
  | .snoc w _ => w.wf

def D.weaker (w : D B Γ .ctx) (f : Form B.cube p) : D (B.add p) Γ .ctx :=
  w.changeFaces (w.wf.cons f) (fun _ i => Entails.hyp (w.wf.cons f) (.tail _ i))

def D.cut {z : J n m} (d : D (B.add p) Γ z) (hp : Holds B p) : D B Γ z := by
  refine d.changeFaces hp.regular.1 ?_
  intro q i
  rcases List.mem_cons.mp i with rfl | j
  · exact hp
  · exact Entails.hyp hp.regular.1 j

end Pilot
