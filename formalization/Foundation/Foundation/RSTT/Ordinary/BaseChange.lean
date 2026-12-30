import Foundation.RSTT.Ordinary.Derivation

/-!
A change of base maps points and supplies entailments for the old
hypotheses. Both cut and point substitution are special cases.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S}

variable {n m k : Nat} {B : Base T n} {U : Base T k} {ρ : PSub S n k}
  {Γ : Ctx S n m} {p q : Tope S n}

theorem leftForm (u : Holds B (.disj p q)) : Form B.cube p := u.proof.form.disj_sides.1
theorem rightForm (u : Holds B (.disj p q)) : Form B.cube q := u.proof.form.disj_sides.2
theorem overlapForm (u : Holds B (.disj p q)) : Form B.cube (.conj p q) :=
  .conj (leftForm u) (rightForm u)

/-- Cite an actual occurrence, including in contexts with repeated assumptions. -/
def bySlot {T : Theory S} {Ξ : CubeCtx S n} {Φ : TopeCtx S n} (w : WF Ξ Φ)
    (i : Slot Φ p) : Sequent T Ξ Φ p := ⟨w, .hyp i (w _ i.mem)⟩

/-- Recover the original occurrence behind a mapped slot, without any
decidability assumption on symbols and without choosing from a Prop. -/
private def original {α β : Type} (f : α → β) {xs : List α} {y : β}
    (i : Slot (xs.map f) y) : Σ x, Slot xs x × PLift (f x = y) :=
  match xs with
  | [] => nomatch i
  | x :: xs =>
    match i with
    | .here => ⟨x, .here, ⟨rfl⟩⟩
    | .there j =>
      let t := original (xs := xs) f j
      ⟨_, .there t.2.1, t.2.2⟩

namespace BaseMap

def holds (h : BaseMap B U ρ) (d : Holds B p) : Holds U (p.subst ρ) := by
  refine ⟨h.wf, (d.proof.subst h.typed).bind ?_⟩
  intro q i _
  obtain ⟨r, hr, ⟨e⟩⟩ := original (Tope.subst ρ) (xs := B.faces) i
  rw [← e]
  exact (h.faces r hr).proof

def add (h : BaseMap B U ρ) (hp : Form B.cube p) :
    BaseMap (B.add p) (U.add (p.subst ρ)) ρ := by
  have f := hp.subst h.typed
  refine ⟨h.typed, h.wf.cons f, ?_⟩
  intro r i
  cases i with
  | here => exact bySlot (h.wf.cons f) .here
  | there j => exact (h.faces r j).weaken f

def up (h : BaseMap B U ρ) (I : Cube S) :
    BaseMap (B.up I) (U.up I) (.lift ρ) := by
  refine ⟨h.typed.lift I, h.wf.subst (.weaken _ I), ?_⟩
  intro r i
  obtain ⟨a, ha, ⟨e⟩⟩ := original (Tope.subst PSub.weaken) (xs := B.faces) i
  rw [← e, Tope.subst_comp, PSub.weaken_lift, ← Tope.subst_comp]
  exact (h.faces a ha).subst (.weaken U.cube I)

def weaken (h : WF B.cube B.faces) (I : Cube S) :
    BaseMap B (B.up I) .weaken :=
  ⟨.weaken _ I, h.subst (.weaken _ I), fun _ j => (bySlot (T := T) h j).subst (.weaken _ I)⟩

def single {I : Cube S} {s : Point S n} (h : WF B.cube B.faces) (hs : Typed B.cube s I) :
    BaseMap (B.up I) B (.single s) := by
  refine ⟨.single hs, h, ?_⟩
  intro r i
  obtain ⟨a, ha, ⟨e⟩⟩ := original (Tope.subst PSub.weaken) (xs := B.faces) i
  rw [← e, Tope.subst_comp, PSub.weaken_single, Tope.subst_id]
  exact bySlot h ha

def id (w : WF B.cube B.faces) : BaseMap B B Point.var :=
  ⟨.id _, w, fun p i => by rw [Tope.subst_id]; exact bySlot w i⟩

def comp {l : Nat} {V : Base T l} {η : PSub S k l}
    (f : BaseMap B U ρ) (g : BaseMap U V η) : BaseMap B V (PSub.comp ρ η) :=
  ⟨f.typed.comp g.typed, g.wf, fun p i => by
    rw [← Tope.subst_comp]
    exact g.holds (f.faces p i)⟩

def over {I : Cube S} (h : BaseMap B U ρ) (ψ : Shape I) :
    BaseMap (B.over ψ) (U.over ψ) (.lift ρ) := by
  have t := (h.up I).add (ψ.atPoint_form (.var 0))
  rw [Shape.atPoint_subst] at t
  exact t

def enter {I : Cube S} (w : WF B.cube B.faces) (ψ : Shape I) :
    BaseMap B (B.over ψ) .weaken :=
  let v := (weaken (B := B) w I)
  let hp := ψ.atPoint_form (Ξ := B.cube.push I) (.var 0)
  ⟨v.typed, v.wf.cons hp, fun _ i => (v.faces _ i).weaken hp⟩

def member {I : Cube S} {ψ : Shape I} {s : Point S n}
    (t : Typed B.cube s I) (h : Holds B (ψ.atPoint s)) :
    BaseMap (B.over ψ) B (.single s) := by
  refine ⟨.single t, h.context, ?_⟩
  intro p i
  cases i with
  | here =>
    rw [Shape.atPoint_subst]
    exact h
  | there i => exact (single h.context t).faces _ i

def restrict {I : Cube S} {φ ψ : Shape I} (w : WF B.cube B.faces)
    (j : Shape.Inclusion T φ ψ) : BaseMap (B.over ψ) (B.over φ) Point.var := by
  let v := (enter (B := B) w φ).wf
  refine ⟨.id _, v, ?_⟩
  intro p i
  rw [Tope.subst_id]
  cases i with
  | here => exact ⟨v, j.apply (.var 0) (.hyp .here v.head)⟩
  | there i => exact bySlot v (.there i)

def holdsAt {I : Cube S} {ψ : Shape I} {s : Point S n}
    (h : BaseMap B U ρ) (e : Holds B (ψ.atPoint s)) :
    Holds U (ψ.atPoint (s.subst ρ)) := by
  rw [← Shape.atPoint_subst]
  exact h.holds e

end BaseMap

set_option maxHeartbeats 800000 in
def Derivation.rebase {n m k : Nat} {B : Base T n} {Γ : Ctx S n m} {z : Judgment S n m}
    {U : Base T k} {ρ : PSub S n k} (d : Derivation B Γ z) (hmap : BaseMap B U ρ) :
    Derivation U (Γ.ps ρ) (z.ps ρ) :=
  match d with
  | .nil _ => .nil hmap.wf
  | .snoc w a => .snoc (w.rebase hmap) (a.rebase hmap)
  | .var w i => by
    simp only [Judgment.ps, Tm.ps, ← Ctx.lookup_ps]
    exact .var (w.rebase hmap) i
  | .unitF w => .unitF (w.rebase hmap)
  | .symbolF a w p v => by
    refine .symbolF a (w.rebase hmap) (p.comp hmap) (fun j => ?_)
    have q := (v j).rebase hmap
    simp only [Judgment.ps, inputType, Ty.mixed, Ty.ps_comp] at q
    exact q
  | .symbolEq a x y e f => by
    refine .symbolEq a (x.rebase hmap) (y.rebase hmap) (e.comp (.refl hmap)) (fun j => ?_)
    have q := (f j).rebase hmap
    simp only [Judgment.ps, inputType, Ty.mixed, Ty.ps_comp] at q
    exact q
  | .pathF c x y => .pathF (c.rebase hmap) (x.rebase hmap) (y.rebase hmap)
  | .piF a p => .piF (a.rebase hmap) (p.rebase hmap)
  | .sigmaF a p => .sigmaF (a.rebase hmap) (p.rebase hmap)
  | .lam a b => .lam (a.rebase hmap) (b.rebase hmap)
  | .app f x => by
    simp only [Judgment.ps, Ty.mixed, TSub.ps_one, Tm.ps]
    exact .app (f.rebase hmap) (x.rebase hmap)
  | .pair a p x y => by
    have y1 := y.rebase hmap
    simp only [Judgment.ps, Ty.mixed, TSub.ps_one] at y1
    exact .pair (a.rebase hmap) (p.rebase hmap) (x.rebase hmap) y1
  | .fst w => .fst (w.rebase hmap)
  | .snd w => by
    simp only [Judgment.ps, Ty.mixed, TSub.ps_one, Tm.ps]
    exact .snd (w.rebase hmap)
  | .piEq a e g => .piEq (a.rebase hmap) (e.rebase hmap) (g.rebase hmap)
  | .sigmaEq a e g => .sigmaEq (a.rebase hmap) (e.rebase hmap) (g.rebase hmap)
  | .reflEq e => .reflEq (e.rebase hmap)
  | .lamEq a b => .lamEq (a.rebase hmap) (b.rebase hmap)
  | .appEq e x h => by
    have h1 := h.rebase hmap
    simp only [Judgment.ps, Ty.mixed, TSub.ps_one] at h1
    simp only [Judgment.ps, Ty.mixed, TSub.ps_one, Tm.ps]
    exact .appEq (e.rebase hmap) (x.rebase hmap) h1
  | .pairEq a p x y h => by
    have y1 := y.rebase hmap
    simp only [Judgment.ps, Ty.mixed, TSub.ps_one] at y1
    have h1 := h.rebase hmap
    simp only [Judgment.ps, Ty.mixed, TSub.ps_one] at h1
    exact .pairEq (a.rebase hmap) (p.rebase hmap) (x.rebase hmap) y1 h1
  | .fstEq e => .fstEq (e.rebase hmap)
  | .sndEq e h => by
    have h1 := h.rebase hmap
    simp only [Judgment.ps, Ty.mixed, TSub.ps_one] at h1
    simp only [Judgment.ps, Ty.mixed, TSub.ps_one, Tm.ps]
    exact .sndEq (e.rebase hmap) h1
  | .piBeta a b x => by
    simp only [Judgment.ps, Ty.mixed, Tm.mixed, TSub.ps_one, Tm.ps]
    exact .piBeta (a.rebase hmap) (b.rebase hmap) (x.rebase hmap)
  | .piEta f => by
    simp only [Judgment.ps, Tm.mixed, Tm.ps]
    exact .piEta (f.rebase hmap)
  | .fstBeta a p x y => by
    have y1 := y.rebase hmap
    simp only [Judgment.ps, Ty.mixed, TSub.ps_one] at y1
    exact .fstBeta (a.rebase hmap) (p.rebase hmap) (x.rebase hmap) y1
  | .sndBeta a p x y h => by
    have y1 := y.rebase hmap
    simp only [Judgment.ps, Ty.mixed, TSub.ps_one] at y1
    have h1 := h.rebase hmap
    simp only [Judgment.ps, Ty.mixed, TSub.ps_one] at h1
    simp only [Judgment.ps, Ty.mixed, TSub.ps_one, Tm.ps]
    exact .sndBeta (a.rebase hmap) (p.rebase hmap) (x.rebase hmap) y1 h1
  | .sigmaEta w => .sigmaEta (w.rebase hmap)
  | .unit w => .unit (w.rebase hmap)
  | .idElim r x d => by
    have r₁ := r.rebase hmap
    have d₁ := d.rebase hmap
    simp only [Judgment.ps, Tm.ps, Ty.jType_ps, Ty.atPath_ps] at r₁ d₁ ⊢
    exact .idElim r₁ (x.rebase hmap) d₁
  | .jBeta r x d => by
    have r₁ := r.rebase hmap
    have d₁ := d.rebase hmap
    simp only [Judgment.ps, Tm.ps, Ty.jType_ps, Ty.atPath_ps] at r₁ d₁ ⊢
    exact .jBeta r₁ (x.rebase hmap) d₁
  | .jEq r e x f d => by
    have r₁ := r.rebase hmap
    have f₁ := f.rebase hmap
    have d₁ := d.rebase hmap
    simp only [Judgment.ps, Tm.ps, Ty.jType_ps, Ty.atPath_ps] at r₁ f₁ d₁ ⊢
    exact .jEq r₁ (e.rebase hmap) (x.rebase hmap) f₁ d₁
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
  | .extF j w c a => by
    have c' := c.rebase (hmap.over _)
    have a' := a.rebase (hmap.over _)
    simp only [Ctx.weak_lift] at c' a'
    exact .extF j (w.rebase hmap) c' a'
  | .extIntro j w c a b r => by
    have c' := c.rebase (hmap.over _)
    have a' := a.rebase (hmap.over _)
    have b' := b.rebase (hmap.over _)
    have r' := r.rebase (hmap.over _)
    simp only [Ctx.weak_lift] at c' a' b' r'
    exact .extIntro j (w.rebase hmap) c' a' b' r'
  | .extEq j w c a => by
    have c' := c.rebase (hmap.over _)
    have a' := a.rebase (hmap.over _)
    simp only [Ctx.weak_lift] at c' a'
    exact .extEq j (w.rebase hmap) c' a'
  | .extLamEq j w c a b r => by
    have c' := c.rebase (hmap.over _)
    have a' := a.rebase (hmap.over _)
    have b' := b.rebase (hmap.over _)
    have r' := r.rebase (hmap.over _)
    simp only [Ctx.weak_lift] at c' a' b' r'
    exact .extLamEq j (w.rebase hmap) c' a' b' r'
  | .extBeta j w c a b r hs u => by
    have c' := c.rebase (hmap.over _)
    have a' := a.rebase (hmap.over _)
    have b' := b.rebase (hmap.over _)
    have r' := r.rebase (hmap.over _)
    simp only [Ctx.weak_lift] at c' a' b' r'
    simp only [Judgment.ps, Tm.ps, Ty.point_ps, Tm.point_ps]
    exact .extBeta j (w.rebase hmap) c' a' b' r' (hs.subst hmap.typed) (hmap.holdsAt u)
  | .evalAt a hs u c => by
    have c' := c.rebase hmap
    simp only [Judgment.ps, Ty.point_ps] at c'
    simp only [Judgment.ps, Tm.ps, Ty.point_ps]
    exact .evalAt (a.rebase hmap) (hs.subst hmap.typed) (hmap.holdsAt u) c'
  | .boundary a hs u => by
    simp only [Judgment.ps, Tm.ps, Ty.point_ps, Tm.point_ps]
    exact .boundary (a.rebase hmap) (hs.subst hmap.typed) (hmap.holdsAt u)
  | .evalEq a hs u => by
    simp only [Judgment.ps, Tm.ps, Ty.point_ps]
    exact .evalEq (a.rebase hmap) (hs.subst hmap.typed) (hmap.holdsAt u)
  | .extEta a => by
    simp only [Judgment.ps, Tm.ps, Tm.weak_lift]
    exact .extEta (a.rebase hmap)
  | .point hs ht e a => by
    simp only [Judgment.ps, Ctx.ps_comp, Ty.ps_comp, Tm.ps_comp, ← PSub.lift_single]
    simp only [← Ctx.ps_comp, ← Ty.ps_comp, ← Tm.ps_comp]
    exact .point (hs.subst hmap.typed) (ht.subst hmap.typed) (hmap.holds e)
      (a.rebase (hmap.up _))
  | .pointOn hs ht u v e a => by
    simp only [Judgment.ps, Ctx.ps_comp, Ty.ps_comp, Tm.ps_comp, ← PSub.lift_single]
    simp only [← Ctx.ps_comp, ← Ty.ps_comp, ← Tm.ps_comp]
    exact .pointOn (hs.subst hmap.typed) (ht.subst hmap.typed) (hmap.holdsAt u) (hmap.holdsAt v)
      (hmap.holds e) (a.rebase (hmap.over _))
  | .star a tail e => by
    have t := tail.ps ρ
    rw [Ctx.ps, TSub.ps_one] at t
    simp only [Judgment.ps, Ty.mixed, Tm.mixed]
    exact .star (a.rebase hmap) t (e.rebase hmap)

@[simp] theorem Judgment.ps_id (z : Judgment S n m) : z.ps Point.var = z := by
  cases z <;> simp [ps]

def Derivation.changeFaces {z : Judgment S n m} (d : Derivation B Γ z) {Ψ : TopeCtx S n} (h : WF B.cube Ψ)
    (f : ∀ q, Slot B.faces q → Sequent T B.cube Ψ q) : Derivation (T := T) ⟨B.cube, Ψ⟩ Γ z := by
  have a := d.rebase (U := ⟨B.cube, Ψ⟩) (ρ := Point.var)
    ⟨.id _, h, fun q i => by rw [Tope.subst_id]; exact f q i⟩
  rw [Ctx.ps_id, Judgment.ps_id] at a
  exact a

theorem Derivation.wf {n m : Nat} {B : Base T n} {Γ : Ctx S n m} :
    Derivation B Γ .ctx → WF B.cube B.faces
  | .nil h => h
  | .snoc w _ => w.wf

def Derivation.weaker (w : Derivation B Γ .ctx) (f : Form B.cube p) : Derivation (B.add p) Γ .ctx :=
  w.changeFaces (w.wf.cons f) (fun _ i => bySlot (w.wf.cons f) (.there i))

def Derivation.cut {z : Judgment S n m} (d : Derivation (B.add p) Γ z) (hp : Holds B p) : Derivation B Γ z := by
  refine d.changeFaces hp.context ?_
  intro q i
  cases i with
  | here => exact hp
  | there j => exact bySlot hp.context j

end RSTT.Ordinary
