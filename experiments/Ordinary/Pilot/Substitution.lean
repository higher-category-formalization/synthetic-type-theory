import Pilot.Simultaneous

/-!
Now substitute in the other judgments. Whenever typing depends on
a term equality, including the overlap of a cover, use replaceEq.
This step precedes regularity.
-/
open RSTT RSTT.Simplicial
namespace Pilot

variable {n m l : Nat} {B : Base n} {Γ : Ctx n m} {p : Tope sig n}

variable {Θ : Ctx n l} {σ : Sub n m l} {A : Ty n m} {a : Tm n m}

def Fits.add (h : Fits B Γ Θ σ) (hp : Form B.cube p) :
    Fits (B.add p) Γ Θ σ where
  target := h.target.weaker hp
  vars i :=
    let wf := h.target.wf.cons hp
    (h.vars i).changeFaces wf (fun _ t => Entails.hyp wf (.tail _ t))

/-- A common recursion for strict renaming and arbitrary substitution.
Lifting only needs the reindexed domain formation, proved by recursion. -/
structure Action where
  Rel : {n m l : Nat} → Base n → Ctx n m → Ctx n l → Sub n m l → Type
  fit : ∀ {n m l} {B : Base n} {Γ : Ctx n m} {Θ : Ctx n l} {σ : Sub n m l},
    Rel B Γ Θ σ → Fits B Γ Θ σ
  add : ∀ {n m l} {B : Base n} {Γ : Ctx n m} {Θ : Ctx n l} {σ : Sub n m l} {p},
    Rel B Γ Θ σ → Form B.cube p → Rel (B.add p) Γ Θ σ
  under : ∀ {n m l} {B : Base n} {Γ : Ctx n m} {Θ : Ctx n l} {σ : Sub n m l} {A : Ty n m},
    Rel B Γ Θ σ → D B Θ (.ty (A.sub σ)) →
      Rel B (Γ.snoc A) (Θ.snoc (A.sub σ)) (Sub.lift σ)

set_option maxHeartbeats 800000 in
/-- The equality case is already available from left weakening and (*). -/
def D.act (K : Action) {n m l : Nat} {B : Base n} {Γ : Ctx n m} {z : J n m}
    {Θ : Ctx n l} {σ : Sub n m l} (d : D B Γ z) (h : K.Rel B Γ Θ σ) :
    D B Θ (z.sub σ) :=
  match z, d with
  | .ctx, _ => (K.fit h).target
  | .eq .., e => e.replaceEq (K.fit h)
  | _, .var _ i => (K.fit h).vars i
  | _, .unitF w => .unitF (w.act K h)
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
    simp only [J.sub, Ty.inst_sub]
    exact .app (f.act K h) (x.act K h)
  | _, .pair a p x y => by
    have b := y.act K h
    simp only [J.sub, Ty.inst_sub] at b
    let f := a.act K h
    exact .pair f (p.act K (K.under h f)) (x.act K h) b
  | _, .fst w => .fst (w.act K h)
  | _, .snd w => by
    simp only [J.sub, Ty.inst_sub]
    exact .snd (w.act K h)
  | _, .piEq a e g =>
    let f := a.act K h
    .piEq f (e.act K h) (g.act K (K.under h f))
  | _, .sigmaEq a e g =>
    let f := a.act K h
    .sigmaEq f (e.act K h) (g.act K (K.under h f))
  | _, .unit w => .unit (w.act K h)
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
structure Strict (B : Base n) (Γ : Ctx n m) (Θ : Ctx n l) (σ : Sub n m l) where
  target : D B Θ .ctx
  index : Fin m → Fin l
  image : ∀ i, σ i = .var (index i)
  lookup : ∀ i, (Γ.lookup i).sub σ = Θ.lookup (index i)

def Strict.fit (h : Strict B Γ Θ σ) : Fits B Γ Θ σ where
  target := h.target
  vars i := by
    rw [h.image, h.lookup]
    exact .var h.target _

def Strict.under (h : Strict B Γ Θ σ) (f : D B Θ (.ty (A.sub σ))) :
    Strict B (Γ.snoc A) (Θ.snoc (A.sub σ)) (Sub.lift σ) where
  target := .snoc h.target f
  index := up h.index
  image i := by
    cases i using Fin.cases with
    | zero => rfl
    | succ i => rw [Sub.lift_succ, h.image]; rfl
  lookup i := by
    cases i using Fin.cases with
    | zero =>
      change (A.sub Sub.shift).sub (Sub.lift σ) = (A.sub σ).sub Sub.shift
      rw [Ty.sub_comp, Sub.shift_lift, Ty.sub_comp]
    | succ i =>
      change ((Γ.lookup i).sub Sub.shift).sub (Sub.lift σ) = (Θ.lookup (h.index i)).sub Sub.shift
      rw [Ty.sub_comp, Sub.shift_lift, ← Ty.sub_comp, h.lookup]

def renameAction : Action where
  Rel := Strict
  fit := Strict.fit
  add h hp := ⟨h.target.weaker hp, h.index, h.image, h.lookup⟩
  under := Strict.under

def D.weaken {z : J n m} (d : D B Γ z) (w : D B (Γ.snoc A) .ctx) :
    D B (Γ.snoc A) (z.sub Sub.shift) :=
  d.act renameAction (σ := Sub.shift) (Θ := Γ.snoc A)
    (show Strict B Γ (Γ.snoc A) Sub.shift from ⟨w, Fin.succ, fun _ => rfl, fun _ => rfl⟩)

def Fits.shift (w : D B (Γ.snoc A) .ctx) : Fits B Γ (Γ.snoc A) Sub.shift :=
  ⟨w, fun i => .var w i.succ⟩

def Fits.one (w : D B Γ .ctx) (t : D B Γ (.tm a A)) :
    Fits B (Γ.snoc A) Γ (Sub.one a) where
  target := w
  vars i := by
    cases i using Fin.cases with
    | zero =>
      change D B Γ (.tm a ((A.sub Sub.shift).sub (Sub.one a)))
      rw [Ty.sub_comp]
      change D B Γ (.tm a (A.sub Tm.var))
      rw [Ty.sub_id]
      exact t
    | succ i =>
      change D B Γ (.tm (.var i) (((Γ.lookup i).sub Sub.shift).sub (Sub.one a)))
      rw [Ty.sub_comp]
      change D B Γ (.tm (.var i) ((Γ.lookup i).sub Tm.var))
      rw [Ty.sub_id]
      exact .var w i

/-- Extend a fit by a variable with a convertible declaration. -/
def Fits.lift (h : Fits B Γ Θ σ) {C : Ty n l}
    (w : D B (Θ.snoc C) .ctx) (e : D B Θ (.te C (A.sub σ))) :
    Fits B (Γ.snoc A) (Θ.snoc C) (Sub.lift σ) where
  target := w
  vars i := by
    cases i using Fin.cases with
    | zero =>
      change D B _ (.tm (.var 0) ((A.sub Sub.shift).sub (Sub.lift σ)))
      rw [Ty.sub_comp, Sub.shift_lift]
      have t := e.weaken w
      simp only [J.sub, Ty.sub_comp] at t
      exact .conv (.var w 0) t
    | succ i =>
      change D B _ (.tm (Sub.lift σ i.succ) (((Γ.lookup i).sub Sub.shift).sub (Sub.lift σ)))
      rw [Sub.lift_succ, Ty.sub_comp, Sub.shift_lift]
      have t := (h.vars i).weaken w
      simp only [J.sub, Ty.sub_comp] at t
      exact t

def substitution : Action where
  Rel := Fits
  fit h := h
  add := Fits.add
  under h f := h.lift (.snoc h.target f) (.tyRefl f)

def D.replace {z : J n m} (d : D B Γ z) (h : Fits B Γ Θ σ) :
    D B Θ (z.sub σ) :=
  d.act substitution (σ := σ) (Θ := Θ) h

private def Parts (B : Base n) : {m : Nat} → Ctx n m → Type
  | _, .nil => Unit
  | _, .snoc Γ A => D B Γ .ctx × D B Γ (.ty A)

private def D.parts {n m : Nat} {B : Base n} {Γ : Ctx n m}
    (w : D B Γ .ctx) : Parts B Γ :=
  match w with
  | .nil _ => ()
  | .snoc g t => (g, t)

def D.openCtx (w : D B (Γ.snoc A) .ctx) : D B Γ .ctx × D B Γ (.ty A) :=
  w.parts

def D.lookup {m : Nat} {Γ : Ctx n m} (w : D B Γ .ctx) (i : Fin m) :
    D B Γ (.ty (Γ.lookup i)) :=
  match m, Γ with
  | _, .nil => Fin.elim0 i
  | _, .snoc _ _ => Fin.cases (w.openCtx.2.replace (.shift w))
      (fun j => (w.openCtx.1.lookup j).replace (.shift w)) i

/-- Strip the tail off a well-formed source context. -/
def Over.base {k j : Nat} {X : Ctx n k} {Y : Ctx n j} {f : Sub n k j}
    (d : Over Γ Θ σ X Y f) (w : D B X .ctx) : D B Γ .ctx :=
  match d with
  | .nil => w
  | .snoc t _ => t.base w.openCtx.1

/-- Lift through every suffix declaration, proving target context validity. -/
def Over.fit {k j : Nat} {X : Ctx n k} {Y : Ctx n j} {f : Sub n k j}
    (d : Over Γ Θ σ X Y f) (h : Fits B Γ Θ σ) (w : D B X .ctx) : Fits B X Y f :=
  match d with
  | .nil => h
  | .snoc t _ =>
    let prev := t.fit h w.openCtx.1
    let a := w.openCtx.2.replace prev
    prev.lift (.snoc prev.target a) (.tyRefl a)

end Pilot
