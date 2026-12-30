import Foundation.Semantics.Classifying.Soundness
import Foundation.RSTT.Ordinary.Derived.Extension

/-!
# Coordinates for the interpretation of mixed substitutions

At the input we have a CwF, an interpretation of the base, types and typed
terms, and a representation of each one-step context extension. There is
no action on the total category of substitutions and no preservation of
display squares at the input. A map realizes a raw substitution if it acts
as prescribed on the base and on each of the finitely many variables.
-/
namespace RSTT.Descent
open Ordinary Semantics Classifying

variable {S : Signature} {T : Language S} {Γ Δ Θ : Context T}
universe o h t s
variable {M : CwF.{o,h,t,s}}

/-- Raw interpretation of the base. Point equality will be needed only for
the two generating comparisons. -/
structure Ground (T : Language S) (M : CwF.{o,h,t,s}) where
  ob : ∀ {n}, Base T n → M.Con
  act : ∀ {n k} {B : Base T n} {U : Base T k} {ρ}, BaseMap B U ρ → M.Hom (ob U) (ob B)
  proof : ∀ {n k} {B : Base T n} {U : Base T k} {ρ} (x y : BaseMap B U ρ), act x = act y
  unit : ∀ {n} {B : Base T n} (w : WF B.cube B.faces), act (BaseMap.id (B := B) w) = M.id (ob B)
  comp : ∀ {n k l} {B : Base T n} {U : Base T k} {V : Base T l} {ρ σ}
    (x : BaseMap B U ρ) (y : BaseMap U V σ), act (x.comp y) = M.comp (act x) (act y)
  point : ∀ {n} {B : Base T n} {U : Base T (n+1)} {a b} (d : PointComparison B a b U),
    act d.left = act d.right

theorem Ground.agree (G : Ground T M) {n k} {B : Base T n} {U : Base T k} {ρ η}
    (e : BaseEq B U ρ η) (x : BaseMap B U ρ) (y : BaseMap B U η) :
    G.act x = G.act y := by
  induction e with
  | refl => exact G.proof _ _
  | symm _ ih => exact (ih _ _).symm
  | trans e _ ih jh => exact (ih x e.action.right).trans (jh _ y)
  | point d => exact (G.proof x d.left).trans ((G.point d).trans (G.proof _ y))
  | comp e f ih jh =>
    have p := e.action
    have q := f.action
    rw [G.proof x (p.left.comp q.left), G.proof y (p.right.comp q.right), G.comp, G.comp,
      ih p.left p.right, jh q.left q.right]

def slot (Γ : Context T) (i : Fin Γ.m) : Value Γ := ⟨.var i, _, .var Γ.wf i⟩
def entry (f : Arrow Δ Γ) (i : Fin Γ.m) := (slot Γ i).pull f

/-- The family of types and typed terms need only be indexed by raw data.
The equations for composition, descent and genericity are outputs below. -/
structure Coordinates (T : Language S) (M : CwF.{o,h,t,s}) where
  base : Ground T M
  obj : Context T → M.Con
  erase : ∀ Γ, M.Hom (obj Γ) (base.ob Γ.base)
  proj : ∀ {Γ} (A : Code Γ), M.Hom (obj A.snoc) (obj Γ)
  ty : ∀ {Γ}, Code Γ → M.Ty (obj Γ)
  val : ∀ {Γ}, Value Γ → M.Tm (obj Γ)

namespace Coordinates
variable (D : Coordinates T M)

structure Matches (f : Arrow Δ Γ) (u : M.Hom (D.obj Δ) (D.obj Γ)) : Prop where
  points : M.comp (D.erase Γ) u = M.comp (D.base.act f.ok.base) (D.erase Δ)
  vars : ∀ i, M.subTm (D.val (slot Γ i)) u = D.val (entry f i)

def nilContext {n} (B : Base T n) (w : WF B.cube B.faces) : Context T :=
  ⟨n, 0, B, .nil, .nil w⟩

/-- Reindexing is a conditional equation over coordinates. It makes no
assumption that a realizing arrow already exists or is chosen coherently. -/
structure Basic : Prop where
  nil : ∀ {n} (B : Base T n) (w : WF B.cube B.faces) {W : M.Con}
    (u : M.Hom W (D.base.ob B)),
    ∃ f : M.Hom W (D.obj (nilContext B w)), M.comp (D.erase _) f = u ∧
      ∀ g, M.comp (D.erase _) g = u → g = f
  head : ∀ {Γ} (A : Code Γ), M.comp (D.erase Γ) (D.proj A) = D.erase A.snoc
  older : ∀ {Γ} (A : Code Γ) (i : Fin Γ.m),
    M.subTm (D.val (slot Γ i)) (D.proj A) = D.val (slot A.snoc i.succ)
  pair : ∀ {Γ} (A : Code Γ) {W : M.Con} (u : M.Hom W (D.obj Γ)) (a : M.Tm W),
    M.tp a = M.subTy (D.ty A) u →
    ∃ v : M.Hom W (D.obj A.snoc), M.comp (D.proj A) v = u ∧ M.subTm (D.val A.last) v = a ∧
      ∀ z, M.comp (D.proj A) z = u → M.subTm (D.val A.last) z = a → z = v
  typed : ∀ {Γ} (a : Value Γ), M.tp (D.val a) = D.ty a.code
  tyRaw : ∀ {Γ} {A B : Code Γ}, A.expr = B.expr → D.ty A = D.ty B
  tmRaw : ∀ {Γ} {a b : Value Γ}, a.expr = b.expr → a.tp = b.tp → D.val a = D.val b
  subTy : ∀ {Γ Δ} (f : Arrow Δ Γ) {u}, D.Matches f u → ∀ A : Code Γ,
    M.subTy (D.ty A) u = D.ty (A.pull f)
  subTm : ∀ {Γ Δ} (f : Arrow Δ Γ) {u}, D.Matches f u → ∀ a : Value Γ,
    M.subTm (D.val a) u = D.val (a.pull f)

structure Laws : Prop extends D.Basic where
  tyEq : ∀ {Γ} {A B : Code Γ}, A.Agree B → D.ty A = D.ty B
  tmEq : ∀ {Γ} {a b : Value Γ}, a.Agree b → D.val a = D.val b

variable {D}
namespace Basic
variable (L : D.Basic)

theorem tail_type (A : Code Γ) (f : Arrow Δ A.snoc) :
    (entry f (0 : Fin (Γ.m+1))).tp = (A.pull (A.projection.comp f)).expr := by
  change ((A.expr.sub TSub.shift).ps f.map.points).sub f.map.terms =
    (A.expr.ps f.map.points).sub (TSub.comp (TSub.ps f.map.points TSub.shift) f.map.terms)
  erw [Ty.mixed, Ty.sub_comp]
  rfl

theorem older_type (A : Code Γ) (f : Arrow Δ A.snoc) (i : Fin Γ.m) :
    (entry (A.projection.comp f) i).tp = (entry f i.succ).tp := by
  change ((Γ.tel.lookup i).ps f.map.points).sub (TSub.comp (TSub.ps f.map.points TSub.shift)
    f.map.terms) = (((Γ.tel.lookup i).sub TSub.shift).ps f.map.points).sub f.map.terms
  erw [Ty.mixed, Ty.sub_comp]
  rfl

theorem induction {P : Context T → Prop}
    (base : ∀ {n} {B : Base T n} (w : WF B.cube B.faces), P (nilContext B w))
    (step : ∀ {Γ : Context T} (A : Code Γ), P Γ → P A.snoc) (X : Context T) : P X := by
  let rec go {n m} {B : Base T n} {Γ : Ctx S n m} (w : WFContext B Γ) :
      P ⟨_, _, B, Γ, w⟩ :=
    match w with
    | .nil w => base w
    | .snoc v a => step (Γ := ⟨_, _, _, _, v⟩) ⟨_,a⟩ (go v)
  exact go X.wf

include L
theorem split (A : Code Γ) (f : Arrow Δ A.snoc) (u : M.Hom (D.obj Δ) (D.obj A.snoc)) :
    D.Matches f u ↔ D.Matches (A.projection.comp f) (M.comp (D.proj A) u) ∧
      M.subTm (D.val A.last) u = D.val (entry f (0 : Fin (Γ.m+1))) := by
  have p : D.base.act (A.projection.comp f).ok.base = D.base.act f.ok.base :=
    D.base.proof _ _
  have v (i : Fin Γ.m) : D.val (entry (A.projection.comp f) i) = D.val (entry f i.succ) :=
    L.tmRaw rfl (older_type A f i)
  constructor
  · intro h
    refine ⟨⟨?_, fun i => ?_⟩, h.vars (0 : Fin (Γ.m+1))⟩
    · erw [← M.assoc, L.head, h.points, p]
      rfl
    · erw [← M.subTm_comp, L.older, v, h.vars]
  · rintro ⟨h,q⟩
    refine ⟨?_, fun i => ?_⟩
    · erw [← L.head, M.assoc, h.points, p]
      rfl
    · change Fin (Γ.m+1) at i
      cases i using Fin.cases with
      | zero => exact q
      | succ i => erw [← L.older, M.subTm_comp, h.vars, v]

theorem realize (f : Arrow Δ Γ) :
    ∃ u, D.Matches f u ∧ ∀ v, D.Matches f v → v = u := by
  revert f
  apply induction (P := fun Γ => ∀ f : Arrow Δ Γ,
    ∃ u, D.Matches f u ∧ ∀ v, D.Matches f v → v = u)
  · intro n B w f
    obtain ⟨u, p, k⟩ := L.nil B w (M.comp (D.base.act f.ok.base) (D.erase Δ))
    exact ⟨u, ⟨p, fun i => Fin.elim0 i⟩, fun v h => k v h.points⟩
  · intro X A ih f
    obtain ⟨u, h, k⟩ := ih (A.projection.comp f)
    let x := entry f (0 : Fin (X.m+1))
    have t : M.tp (D.val x) = M.subTy (D.ty A) u :=
      (L.typed x).trans ((L.tyRaw (tail_type A f)).trans
        (L.subTy _ h A).symm)
    obtain ⟨v, p, q, w⟩ := L.pair A u (D.val x) t
    refine ⟨v, (L.split A f v).mpr ⟨p.symm ▸ h, q⟩, ?_⟩
    intro z r
    obtain ⟨s, b⟩ := (L.split A f z).mp r
    exact w z (k _ s) b

noncomputable def eval (f : Arrow Δ Γ) : M.Hom (D.obj Δ) (D.obj Γ) :=
  (L.realize f).choose

theorem computes (f : Arrow Δ Γ) : D.Matches f (L.eval f) := (L.realize f).choose_spec.1

theorem unique (f : Arrow Δ Γ) (u : M.Hom (D.obj Δ) (D.obj Γ)) (h : D.Matches f u) :
    L.eval f = u := ((L.realize f).choose_spec.2 u h).symm

theorem value (f : Arrow Δ Γ) (x : Value Γ) :
    M.subTm (D.val x) (L.eval f) = D.val (x.pull f) := L.subTm _ (L.computes f) _

theorem code (f : Arrow Δ Γ) (A : Code Γ) :
    M.subTy (D.ty A) (L.eval f) = D.ty (A.pull f) := L.subTy _ (L.computes f) _

theorem unit (Γ : Context T) : L.eval (Arrow.identity Γ) = M.id _ := by
  apply L.unique
  constructor
  · change M.comp (D.erase Γ) _ = M.comp (D.base.act (.id Γ.wf.wf)) (D.erase Γ)
    erw [D.base.unit, M.comp_id, M.id_comp]
  · intro i
    rw [M.subTm_id]
    exact L.tmRaw rfl (Arrow.ty_id (Γ.tel.lookup i)).symm

theorem comp (f : Arrow Δ Γ) (g : Arrow Θ Δ) :
    L.eval (f.comp g) = M.comp (L.eval f) (L.eval g) := by
  apply L.unique
  constructor
  · have h := D.base.comp f.ok.base g.ok.base
    rw [← M.assoc, (L.computes f).points, M.assoc, (L.computes g).points, ← M.assoc, ← h]
    rfl
  · intro i
    rw [← M.subTm_comp, (L.computes f).vars, L.value]
    exact L.tmRaw rfl (f.ty_comp g (Γ.tel.lookup i)).symm

theorem projection (A : Code Γ) : L.eval A.projection = D.proj A := by
  apply L.unique
  constructor
  · have h : D.base.act A.projection.ok.base = M.id (D.base.ob Γ.base) := D.base.unit Γ.wf.wf
    erw [L.head, h, M.id_comp]
  · intro i
    rw [L.older]
    have e : (entry A.projection i).tp = (Γ.tel.lookup i).sub TSub.shift := by
      change ((Γ.tel.lookup i).ps Point.var).sub TSub.shift = _
      rw [Ty.ps_id]
    exact L.tmRaw rfl e.symm

end Basic
namespace Laws
variable (L : D.Laws)
include L

theorem respects {f g : Arrow Δ Γ} (e : f.Agree g) : L.toBasic.eval f = L.toBasic.eval g := by
  apply L.toBasic.unique
  constructor
  · rw [(L.toBasic.computes g).points, D.base.agree e.points f.ok.base g.ok.base]
  · intro i
    exact ((L.toBasic.computes g).vars i).trans (L.tmEq (Value.pullAgree
      (Value.Agree.refl (slot Γ i)) e.symm))

end Laws
end Coordinates
end RSTT.Descent
