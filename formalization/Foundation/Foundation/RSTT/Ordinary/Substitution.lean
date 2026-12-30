import Foundation.RSTT.Ordinary.Simultaneous

/-!
Now substitute in the other judgments. Whenever typing depends on
a term equality, including the overlap of a cover, use replaceEq.
This step precedes regularity.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S}

variable {n m l : Nat} {B : Base T n} {Γ : Ctx S n m} {p : Tope S n}

variable {Θ : Ctx S n l} {σ : TSub S n m l} {A : Ty S n m} {a : Tm S n m}

def TypedSubst.add (h : TypedSubst B Γ Θ σ) (hp : Form B.cube p) :
    TypedSubst (B.add p) Γ Θ σ where
  target := h.target.weaker hp
  vars i :=
    let wf := h.target.wf.cons hp
    (h.vars i).changeFaces wf (fun _ t => bySlot wf (.there t))

def TypedSubst.over {I : Cube S} (h : TypedSubst B Γ Θ σ) (ψ : Shape I) :
    TypedSubst (B.over ψ) (Γ.ps .weaken) (Θ.ps .weaken) (TSub.ps .weaken σ) where
  target := h.target.rebase (.enter h.target.wf ψ)
  vars i := by
    rw [Ctx.lookup_ps, ← Ty.mixed]
    exact (h.vars i).rebase (.enter h.target.wf ψ)

/-- A common recursion for strict renaming and arbitrary substitution.
Lifting only needs the reindexed domain formation, proved by recursion. -/
structure Action (T : Language S) where
  Rel : {n m l : Nat} → Base T n → Ctx S n m → Ctx S n l → TSub S n m l → Type
  fit : ∀ {n m l} {B : Base T n} {Γ : Ctx S n m} {Θ : Ctx S n l} {σ : TSub S n m l},
    Rel B Γ Θ σ → TypedSubst B Γ Θ σ
  add : ∀ {n m l} {B : Base T n} {Γ : Ctx S n m} {Θ : Ctx S n l} {σ : TSub S n m l} {p},
    Rel B Γ Θ σ → Form B.cube p → Rel (B.add p) Γ Θ σ
  over : ∀ {n m l : Nat} {B : Base T n} {Γ : Ctx S n m} {Θ : Ctx S n l} {σ : TSub S n m l}
    {I : Cube S}, Rel B Γ Θ σ → (ψ : Shape I) →
    Rel (B.over ψ) (Γ.ps .weaken) (Θ.ps .weaken) (TSub.ps .weaken σ)
  under : ∀ {n m l} {B : Base T n} {Γ : Ctx S n m} {Θ : Ctx S n l} {σ : TSub S n m l} {A : Ty S n m},
    Rel B Γ Θ σ → Derivation B Θ (.ty (A.sub σ)) →
      Rel B (Γ.snoc A) (Θ.snoc (A.sub σ)) (TSub.lift σ)

set_option maxHeartbeats 3000000 in
/-- The equality case is already available from left weakening and (*). -/
def Derivation.act (K : Action T) {n m l : Nat} {B : Base T n} {Γ : Ctx S n m} {z : Judgment S n m}
    {Θ : Ctx S n l} {σ : TSub S n m l} (d : Derivation B Γ z) (h : K.Rel B Γ Θ σ) :
    Derivation B Θ (z.sub σ) :=
  match z, d with
  | .ctx, _ => (K.fit h).target
  | .eq .., e => e.replaceEq (K.fit h)
  | _, .var _ i => (K.fit h).vars i
  | _, .unitF w => .unitF (w.act K h)
  | _, .symbolF a w p v => by
    refine .symbolF a (w.act K h) p (fun j => ?_)
    have q := (v j).act K h
    simp only [Judgment.sub, inputType, Ty.sub_comp] at q
    exact q
  | _, .symbolEq a x y e f => by
    refine .symbolEq a (x.act K h) (y.act K h) e (fun j => ?_)
    have q := (f j).replaceEq (K.fit h)
    simp only [inputType, Ty.sub_comp] at q
    exact q
  | _, .pathF c x y => .pathF (c.act K h) (x.act K h) (y.act K h)
  | _, .piF a p =>
    let f := a.act K h
    .piF f (p.act K (K.under h f))
  | _, .sigmaF a p =>
    let f := a.act K h
    .sigmaF f (p.act K (K.under h f))
  | _, .lam a b =>
    let f := a.act K h
    .lam f (b.act K (K.under h f))
  | _, .app f x => by
    simp only [Judgment.sub, Ty.inst_sub]
    exact .app (f.act K h) (x.act K h)
  | _, .pair a p x y => by
    have b := y.act K h
    simp only [Judgment.sub, Ty.inst_sub] at b
    let f := a.act K h
    exact .pair f (p.act K (K.under h f)) (x.act K h) b
  | _, .fst w => .fst (w.act K h)
  | _, .snd w => by
    simp only [Judgment.sub, Ty.inst_sub]
    exact .snd (w.act K h)
  | _, .piEq a e g =>
    let f := a.act K h
    .piEq f (e.act K h) (g.act K (K.under h f))
  | _, .sigmaEq a e g =>
    let f := a.act K h
    .sigmaEq f (e.act K h) (g.act K (K.under h f))
  | _, .extF j w c a =>
    .extF j (w.act K h) (c.act K (K.over h _)) (a.act K (K.over h _))
  | _, .extEq j w c a =>
    .extEq j (w.act K h) (c.act K (K.over h _)) (a.replaceEq ((K.fit h).over _))
  | _, .extIntro j w c a b r =>
    .extIntro j (w.act K h) (c.act K (K.over h _)) (a.act K (K.over h _))
      (b.act K (K.over h _)) (r.replaceEq ((K.fit h).over _))
  | _, .evalAt a hs u c => by
    have c' := c.act K h
    simp only [Judgment.sub, Ty.point_sub] at c'
    simp only [Judgment.sub, Tm.sub, Ty.point_sub]
    exact .evalAt (a.act K h) hs u c'
  | _, .unit w => .unit (w.act K h)
  | _, .idElim r x d => by
    have r₁ := r.act K h
    have d₁ := d.act K h
    simp only [Judgment.sub, Tm.sub, Ty.jType_sub, Ty.atPath_sub] at r₁ d₁ ⊢
    exact .idElim r₁ (x.act K h) d₁
  | _, .introId x => .introId (x.act K h)
  | _, .conv x e => .conv (x.act K h) (e.act K h)
  | _, .tyRefl x => .tyRefl (x.act K h)
  | _, .tySym e => .tySym (e.act K h)
  | _, .tyTrans e g => .tyTrans (e.act K h) (g.act K h)
  | _, .pathEq e f g => .pathEq (e.act K h) (f.replaceEq (K.fit h)) (g.replaceEq (K.fit h))
  | _, .abort u x => .abort u (x.act K h)
  | _, .glue u c x y e =>
    .glue u (c.act K h)
      (x.act K (K.add h (leftForm u)))
      (y.act K (K.add h (rightForm u)))
      (e.replaceEq ((K.fit h).add (overlapForm u)))

/-- A renaming with literal lookup equality lifts without first having
a weakening theorem for general terms. -/
structure StrictRen (B : Base T n) (Γ : Ctx S n m) (Θ : Ctx S n l) (σ : TSub S n m l) where
  target : Derivation B Θ .ctx
  index : Fin m → Fin l
  image : ∀ i, σ i = .var (index i)
  lookup : ∀ i, (Γ.lookup i).sub σ = Θ.lookup (index i)

def StrictRen.fit (h : StrictRen B Γ Θ σ) : TypedSubst B Γ Θ σ where
  target := h.target
  vars i := by
    rw [h.image, h.lookup]
    exact .var h.target _

def StrictRen.under (h : StrictRen B Γ Θ σ) (f : Derivation B Θ (.ty (A.sub σ))) :
    StrictRen B (Γ.snoc A) (Θ.snoc (A.sub σ)) (TSub.lift σ) where
  target := .snoc h.target f
  index := up h.index
  image i := by
    cases i using Fin.cases with
    | zero => rfl
    | succ i => rw [TSub.lift_succ, h.image]; rfl
  lookup i := by
    cases i using Fin.cases with
    | zero =>
      change (A.sub TSub.shift).sub (TSub.lift σ) = (A.sub σ).sub TSub.shift
      rw [Ty.sub_comp, TSub.shift_lift, Ty.sub_comp]
    | succ i =>
      change ((Γ.lookup i).sub TSub.shift).sub (TSub.lift σ) = (Θ.lookup (h.index i)).sub TSub.shift
      rw [Ty.sub_comp, TSub.shift_lift, ← Ty.sub_comp, h.lookup]

def renameAction : Action T where
  Rel := StrictRen (T := T)
  fit := StrictRen.fit
  add h hp := ⟨h.target.weaker hp, h.index, h.image, h.lookup⟩
  over h ψ := {
    target := h.target.rebase (.enter h.target.wf ψ)
    index := h.index
    image i := by rw [TSub.ps, h.image]; rfl
    lookup i := by rw [Ctx.lookup_ps, ← Ty.mixed, h.lookup, Ctx.lookup_ps]
  }
  under := StrictRen.under

def Derivation.weaken {z : Judgment S n m} (d : Derivation B Γ z) (w : Derivation B (Γ.snoc A) .ctx) :
    Derivation B (Γ.snoc A) (z.sub TSub.shift) :=
  d.act renameAction (σ := TSub.shift) (Θ := Γ.snoc A)
    (show StrictRen B Γ (Γ.snoc A) TSub.shift from ⟨w, Fin.succ, fun _ => rfl, fun _ => rfl⟩)

def TypedSubst.shift (w : Derivation B (Γ.snoc A) .ctx) : TypedSubst B Γ (Γ.snoc A) TSub.shift :=
  ⟨w, fun i => .var w i.succ⟩

def TypedSubst.one (w : Derivation B Γ .ctx) (t : Derivation B Γ (.tm a A)) :
    TypedSubst B (Γ.snoc A) Γ (TSub.one a) where
  target := w
  vars i := by
    cases i using Fin.cases with
    | zero =>
      change Derivation B Γ (.tm a ((A.sub TSub.shift).sub (TSub.one a)))
      rw [Ty.sub_comp]
      change Derivation B Γ (.tm a (A.sub Tm.var))
      rw [Ty.sub_id]
      exact t
    | succ i =>
      change Derivation B Γ (.tm (.var i) (((Γ.lookup i).sub TSub.shift).sub (TSub.one a)))
      rw [Ty.sub_comp]
      change Derivation B Γ (.tm (.var i) ((Γ.lookup i).sub Tm.var))
      rw [Ty.sub_id]
      exact .var w i

/-- Extend a fit by a variable with a convertible declaration. -/
def TypedSubst.lift (h : TypedSubst B Γ Θ σ) {C : Ty S n l}
    (w : Derivation B (Θ.snoc C) .ctx) (e : Derivation B Θ (.te C (A.sub σ))) :
    TypedSubst B (Γ.snoc A) (Θ.snoc C) (TSub.lift σ) where
  target := w
  vars i := by
    cases i using Fin.cases with
    | zero =>
      change Derivation B _ (.tm (.var 0) ((A.sub TSub.shift).sub (TSub.lift σ)))
      rw [Ty.sub_comp, TSub.shift_lift]
      have t := e.weaken w
      simp only [Judgment.sub, Ty.sub_comp] at t
      exact .conv (.var w 0) t
    | succ i =>
      change Derivation B _ (.tm (TSub.lift σ i.succ) (((Γ.lookup i).sub TSub.shift).sub (TSub.lift σ)))
      rw [TSub.lift_succ, Ty.sub_comp, TSub.shift_lift]
      have t := (h.vars i).weaken w
      simp only [Judgment.sub, Ty.sub_comp] at t
      exact t

def substitution : Action T where
  Rel := TypedSubst (T := T)
  fit h := h
  add := TypedSubst.add
  over := TypedSubst.over
  under h f := h.lift (.snoc h.target f) (.tyRefl f)

def Derivation.replace {z : Judgment S n m} (d : Derivation B Γ z) (h : TypedSubst B Γ Θ σ) :
    Derivation B Θ (z.sub σ) :=
  d.act substitution (σ := σ) (Θ := Θ) h

private def Parts (B : Base T n) : {m : Nat} → Ctx S n m → Type
  | _, .nil => Unit
  | _, .snoc Γ A => Derivation B Γ .ctx × Derivation B Γ (.ty A)

private def Derivation.parts {n m : Nat} {B : Base T n} {Γ : Ctx S n m}
    (w : Derivation B Γ .ctx) : Parts B Γ :=
  match w with
  | .nil _ => ()
  | .snoc g t => (g, t)

def Derivation.openCtx (w : Derivation B (Γ.snoc A) .ctx) : Derivation B Γ .ctx × Derivation B Γ (.ty A) :=
  w.parts

def Derivation.lookup {m : Nat} {Γ : Ctx S n m} (w : Derivation B Γ .ctx) (i : Fin m) :
    Derivation B Γ (.ty (Γ.lookup i)) :=
  match m, Γ with
  | _, .nil => Fin.elim0 i
  | _, .snoc _ _ => Fin.cases (w.openCtx.2.replace (.shift w))
      (fun j => (w.openCtx.1.lookup j).replace (.shift w)) i

/-- Strip the tail off a well-formed source context. -/
def Over.base {k j : Nat} {X : Ctx S n k} {Y : Ctx S n j} {f : TSub S n k j}
    (d : Over Γ Θ σ X Y f) (w : Derivation B X .ctx) : Derivation B Γ .ctx :=
  match d with
  | .nil => w
  | .snoc t _ => t.base w.openCtx.1

/-- Lift through every suffix declaration, proving target context validity. -/
def Over.fit {k j : Nat} {X : Ctx S n k} {Y : Ctx S n j} {f : TSub S n k j}
    (d : Over Γ Θ σ X Y f) (h : TypedSubst B Γ Θ σ) (w : Derivation B X .ctx) : TypedSubst B X Y f :=
  match d with
  | .nil => h
  | .snoc t _ =>
    let prev := t.fit h w.openCtx.1
    let a := w.openCtx.2.replace prev
    prev.lift (.snoc prev.target a) (.tyRefl a)

end RSTT.Ordinary
