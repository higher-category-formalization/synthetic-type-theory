import Foundation.Semantics.Descent.Structural

/-!
# Figure 3 from restriction and separation

The local equations concern restrictions to the two faces, not an
arbitrary context entailing one of them. Uniqueness is required only
within one fiber of the type-of-term operation.
-/
namespace RSTT.Descent
open Ordinary Semantics Classifying
universe o h t s
variable {S : Signature} {T : Language S} {M : CwF.{o,h,t,s}}
  {n m : Nat} {B : Base T n} {Γ : Ctx S n m} {A C P : Ty S n m}
  {a b c : Tm S n m}

namespace Coordinates
variable {D : Coordinates T M}

variable {p q : Tope S n} {a' b' : Tm S n m}

def faces {U : Base T n} (w : WFContext B Γ) (v : WFContext U Γ)
    (r : BaseMap B U Point.var) : Arrow (fiber v) (fiber w) :=
  ⟨⟨Point.var,Tm.var⟩, ⟨r, by
    change TypedSubst U (Γ.ps Point.var) Γ Tm.var
    rw [Ctx.ps_id]
    exact .id v⟩⟩

def inclusion (w : WFContext B Γ) (h : Form B.cube p) :
    Arrow (fiber (w.weaker h)) (fiber w) :=
  faces w _ ⟨.id _, w.wf.cons h, fun _ i => by
    rw [Tope.subst_id]
    exact bySlot (w.wf.cons h) (.there i)⟩

def discharge (w : WFContext B Γ) (h : Holds B p) :
    Arrow (fiber w) (fiber (w.weaker h.proof.form)) :=
  faces _ w ⟨.id _, w.wf, fun _ i => by
    rw [Tope.subst_id]
    cases i with
    | here => exact h
    | there j => exact bySlot w.wf j⟩

theorem Basic.facesEq (L : D.Basic) {U : Base T n} (w : WFContext B Γ) (v : WFContext U Γ)
    (r : BaseMap B U Point.var) (x : HasType B Γ a A) (y : HasType U Γ a A) :
    M.subTm (D.val (sectionAt w x)) (L.eval (faces w v r)) = D.val (sectionAt v y) := by
  rw [L.value]
  exact L.tmRaw ((Tm.sub_id _).trans (Tm.ps_id _)) ((Ty.sub_id _).trans (Ty.ps_id _))

structure Covers (D : Coordinates T M) : Prop extends D.Coherent where
  empty : ∀ {n m} {B : Base T n} {Γ : Ctx S n m}, Holds B .bot → ∀ (w : WFContext B Γ)
    (x y : M.Tm (D.obj (fiber w))), M.tp x = M.tp y → x = y
  separated : ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {p q} (u : Holds B (.disj p q))
    (w : WFContext B Γ) (x y : M.Tm (D.obj (fiber w))), M.tp x = M.tp y →
    M.subTm x (toCoherent.toBasic.eval (inclusion w (leftForm u))) =
      M.subTm y (toCoherent.toBasic.eval (inclusion w (leftForm u))) →
    M.subTm x (toCoherent.toBasic.eval (inclusion w (rightForm u))) =
      M.subTm y (toCoherent.toBasic.eval (inclusion w (rightForm u))) → x = y
  branches : ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {p q A a b},
    Holds B (.disj p q) → IsType B Γ A →
    HasType (B.add p) Γ a A → HasType (B.add q) Γ b A →
    TmEq (B.add (.conj p q)) Γ a b A → D.TermEq (B.add (.conj p q)) Γ a b A →
    D.TermEq (B.add p) Γ (.glue p q a b) a A ∧ D.TermEq (B.add q) Γ (.glue p q a b) b A

namespace Covers
variable (L : D.Covers)
include L

theorem abortEq (h : Holds B .bot) : D.TermEq B Γ a .abort A := by
  intro w x y
  exact L.empty h w _ _ ((L.typed _).trans ((L.tyRaw (A := (sectionAt w x).code) (B := (sectionAt w y).code) rfl).trans (L.typed _).symm))

theorem localize (u : Holds B (.disj p q))
    (l : D.TermEq (B.add p) Γ a b A) (r : D.TermEq (B.add q) Γ a b A) :
    D.TermEq B Γ a b A := by
  intro w x y
  have e {z : Tope S n} (h : Form B.cube z) (j : D.TermEq (B.add z) Γ a b A) :
      M.subTm (D.val (sectionAt w x)) (L.toBasic.eval (inclusion w h)) =
        M.subTm (D.val (sectionAt w y)) (L.toBasic.eval (inclusion w h)) := by
    unfold inclusion
    rw [L.toBasic.facesEq _ _ _ _ (x.addHyp w h), L.toBasic.facesEq _ _ _ _ (y.addHyp w h)]
    exact j _ _ _
  exact L.separated u w _ _ ((L.typed _).trans ((L.tyRaw (A := (sectionAt w x).code) (B := (sectionAt w y).code) rfl).trans (L.typed _).symm))
    (e _ l) (e _ r)

theorem release (h : Holds B p) (i : D.TermEq (B.add p) Γ a b A) : D.TermEq B Γ a b A := by
  intro w x y
  have e := congrArg (fun t => M.subTm t (L.toBasic.eval (discharge w h)))
    (i (w.weaker h.proof.form) (x.addHyp w h.proof.form) (y.addHyp w h.proof.form))
  unfold discharge at e
  rw [L.toBasic.facesEq _ _ _ _ x, L.toBasic.facesEq _ _ _ _ y] at e
  exact e

theorem eta (u : Holds B (.disj p q)) (x : HasType B Γ a A) :
    D.TermEq B Γ a (.glue p q a a) A := by
  obtain ⟨l,r⟩ := L.branches u x.regular.out (x.addHyp x.regular.ctx (leftForm u))
    (x.addHyp x.regular.ctx (rightForm u)) (.refl (x.addHyp x.regular.ctx (overlapForm u)))
    (fun _ _ _ => L.tmRaw rfl rfl)
  exact L.localize u (fun w i j => (l w j i).symm) (fun w i j => (r w j i).symm)

theorem glueEq (u : Holds B (.disj p q)) (t : IsType B Γ A)
    (l : TmEq (B.add p) Γ a a' A) (r : TmEq (B.add q) Γ b b' A)
    (x : TmEq (B.add (.conj p q)) Γ a b A) (y : TmEq (B.add (.conj p q)) Γ a' b' A)
    (i : D.TermEq (B.add p) Γ a a' A) (j : D.TermEq (B.add q) Γ b b' A)
    (m₁ : D.TermEq (B.add (.conj p q)) Γ a b A)
    (m₂ : D.TermEq (B.add (.conj p q)) Γ a' b' A) :
    D.TermEq B Γ (.glue p q a b) (.glue p q a' b') A := by
  let a₁ := l.regular.out.2.1
  let a₂ := l.regular.out.2.2
  let b₁ := r.regular.out.2.1
  let b₂ := r.regular.out.2.2
  obtain ⟨f,g⟩ := L.branches u t a₁ b₁ x m₁
  obtain ⟨f',g'⟩ := L.branches u t a₂ b₂ y m₂
  exact L.localize u
    (fun w s t => (f w s a₁).trans ((i w a₁ a₂).trans (f' w t a₂).symm))
    (fun w s t => (g w s b₁).trans ((j w b₁ b₂).trans (g' w t b₂).symm))

end Covers

end Coordinates
end RSTT.Descent
