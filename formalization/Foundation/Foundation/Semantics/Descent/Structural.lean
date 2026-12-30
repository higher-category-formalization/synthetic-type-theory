import Foundation.Semantics.Descent.Coordinates

/-!
# Structural equations from the type and term coordinates

Convertibility of types alone is never used to equate any two
observations. The conversion law needs an equality in the target as well.
The syntax is used to type intermediate terms and substitutions.
-/
namespace RSTT.Descent
open Ordinary Semantics Classifying
universe o h t s
variable {S : Signature} {T : Language S} {M : CwF.{o,h,t,s}}
  {n m : Nat} {B : Base T n} {Γ : Ctx S n m} {A C P : Ty S n m}
  {a b c : Tm S n m}

namespace Coordinates
variable {D : Coordinates T M}

def fiber (w : WFContext B Γ) : Context T := ⟨n, m, B, Γ, w⟩

def family (w : WFContext B Γ) (d : IsType B Γ A) : Code (fiber w) := ⟨A, d⟩
def sectionAt (w : WFContext B Γ) (d : HasType B Γ a A) : Value (fiber w) := ⟨a, A, d⟩

def TypeEq (D : Coordinates T M) (B : Base T n) (Γ : Ctx S n m) (A C : Ty S n m) : Prop :=
  ∀ (w : WFContext B Γ) (x : IsType B Γ A) (y : IsType B Γ C),
    D.ty (family w x) = D.ty (family w y)

def TermEq (D : Coordinates T M) (B : Base T n) (Γ : Ctx S n m)
    (a b : Tm S n m) (A : Ty S n m) : Prop :=
  ∀ (w : WFContext B Γ) (x : HasType B Γ a A) (y : HasType B Γ b A),
    D.val (sectionAt w x) = D.val (sectionAt w y)

structure Coherent (D : Coordinates T M) : Prop extends D.Basic where
  convert : ∀ {X} {x y : Value X}, x.expr = y.expr →
    TyEq X.base X.tel x.tp y.tp → D.ty x.code = D.ty y.code → D.val x = D.val y

namespace Coherent
variable (L : D.Coherent)
include L

theorem change (e : TyEq B Γ A C) (t : D.TypeEq B Γ A C) (p : D.TermEq B Γ a b A) :
    D.TermEq B Γ a b C := by
  intro w x y
  have h (x : HasType B Γ a C) : D.val (sectionAt w x) = D.val (sectionAt w (.conv x (.tySym e))) :=
    L.convert rfl (.tySym e) (t _ _ _).symm
  exact (h x).trans ((p _ _ (.conv y (.tySym e))).trans (L.convert rfl e (t _ _ _)))

/-- Once the points agree, agreement in each left fiber suffices.
The two types of each variable may differ. Their semantic equality follows
by reindexing the last type along equal maps for the shorter telescope. -/
theorem congr {X Y : Context T} {f g : Arrow Y X} (e : f.Agree g)
    (h : ∀ i, D.TermEq Y.base Y.tel (f.map.terms i) (g.map.terms i) (f.ty (X.tel.lookup i))) : L.toBasic.eval f = L.toBasic.eval g := by
  revert f g
  apply Basic.induction (P := fun X => ∀ {f g : Arrow Y X}, f.Agree g →
    (∀ i, D.TermEq Y.base Y.tel (f.map.terms i) (g.map.terms i) (f.ty (X.tel.lookup i))) → L.toBasic.eval f = L.toBasic.eval g)
  · intro n B w f g e _
    apply L.toBasic.unique
    constructor
    · rw [(L.toBasic.computes g).points, D.base.agree e.points f.ok.base g.ok.base]
    · exact fun i => Fin.elim0 i
  · intro Z A ih f g e h
    have r := ih ((Arrow.Agree.refl A.projection).comp e) (by
      intro i
      have t := Basic.older_type A f i
      change D.TermEq _ _ (f.map.terms i.succ) (g.map.terms i.succ)
        (entry (A.projection.comp f) i).tp
      rw [t]
      exact h i.succ)
    apply L.toBasic.unique
    apply (L.toBasic.split A f _).mpr
    obtain ⟨p,q⟩ := (L.toBasic.split A g _).mp (L.toBasic.computes g)
    constructor
    · rw [← L.toBasic.unique _ _ p, ← r]
      exact L.toBasic.computes _
    · let i : Fin (Z.m+1) := 0
      have k := h i Y.wf (entry f i).ok (e.vars i).regular.out.2.2
      refine q.trans (Eq.trans ?_ k.symm)
      refine L.convert rfl (e.symm.types A.last.code.ok) ?_
      have t (u : Arrow Y A.snoc) :
          D.ty (entry u (0 : Fin (Z.m+1))).code =
            M.subTy (D.ty A) (L.toBasic.eval (A.projection.comp u)) :=
        (L.tyRaw (Basic.tail_type A u)).trans (L.toBasic.code _ A).symm
      refine (t g).trans ?_
      rw [← r, L.toBasic.code]
      exact L.tyRaw (Basic.tail_type A f).symm

/-- One argument for both (2.2) and pointOn. The comparison over the shape
uses precisely the face hypotheses of the generic derivation. -/
theorem points {U : Base T (n+1)} {Δ : Ctx S (n+1) m} {a : Tm S (n+1) m} {A : Ty S (n+1) m}
    {s t : Point S n} (c : PointComparison B s t U) (d : HasType U Δ a A) :
    D.TermEq B (Δ.ps (.single s)) (a.ps (.single s)) (a.ps (.single t)) (A.ps (.single s)) := by
  intro w x y
  let X := fiber d.regular.ctx
  let Y := fiber w
  let f : Arrow Y X := ⟨⟨.single s, Tm.var⟩, ⟨c.left, .id w⟩⟩
  let g : Arrow Y X := ⟨⟨.single t, Tm.var⟩, ⟨c.right, (d.regular.ctx.compareCtxWith c).fit⟩⟩
  let e : f.Agree g := ⟨.point c, fun i => .refl (f.typing i)⟩
  have r := L.congr e (fun _ _ _ _ => L.tmRaw rfl rfl)
  let z : Value X := sectionAt d.regular.ctx d
  have u : D.val (sectionAt w x) = D.val (z.pull f) :=
    L.tmRaw (Tm.sub_id _).symm (Ty.sub_id _).symm
  have v : D.ty (z.pull g).code = D.ty (sectionAt w y).code := by
    refine (L.tyRaw (A := (z.pull g).code) (B := z.code.pull g) rfl).trans ?_
    calc
      _ = M.subTy (D.ty z.code) (L.toBasic.eval g) := (L.toBasic.code g z.code).symm
      _ = _ := by rw [← r, L.toBasic.code]; exact L.tyRaw (Ty.sub_id _)
  have a' : TyEq Y.base Y.tel (g.ty A) (A.ps (.single s)) := by
    have t := e.symm.types d.regular.out
    change TyEq _ _ _ ((A.ps (.single s)).sub Tm.var) at t
    rw [Ty.sub_id] at t
    exact t
  refine u.trans ((L.toBasic.value f z).symm.trans ?_)
  rw [r, L.toBasic.value]
  exact L.convert (Tm.sub_id _) a' v

/-- All ordinary substitutions, including substitutions below a suffix. -/
theorem subst {k : Nat} {Δ : Ctx S n k} {σ : TSub S n m k}
    (r : TypedSubst B Γ Δ σ) (e : TmEq B Γ a b A) (h : D.TermEq B Γ a b A) :
    D.TermEq B Δ (a.sub σ) (b.sub σ) (A.sub σ) := by
  intro w x y
  let X := fiber e.regular.ctx
  let Y := fiber w
  let f : Arrow Y X := ⟨⟨Point.var, σ⟩, ⟨.id w.wf, by
    change TypedSubst B (Γ.ps Point.var) Δ σ
    rw [Ctx.ps_id]
    exact r⟩⟩
  have aux {a : Tm S n m} (z : HasType B Γ a A) (v : HasType B Δ (a.sub σ) (A.sub σ)) :
      M.subTm (D.val (sectionAt e.regular.ctx z)) (L.toBasic.eval f) = D.val (sectionAt w v) :=
    (L.toBasic.value f _).trans (L.tmRaw (congrArg (·.sub σ) (Tm.ps_id _))
      (congrArg (·.sub σ) (Ty.ps_id _)))
  refine (aux e.regular.out.2.1 x).symm.trans ?_
  rw [h _ _ e.regular.out.2.2]
  exact aux _ y

end Coherent

end Coordinates
end RSTT.Descent
