import Foundation.Semantics.Descent.Covers
import Foundation.Semantics.Descent.Criterion

/-!
# Reindexing the comparison and descent over a cover

The two restrictions of a given typing need only have *some* witnesses.
The proof uses neither a chosen functor on substitutions nor Basic.
-/
namespace RSTT.Descent
open Ordinary Semantics Classifying
universe o h t s
variable {S : Signature} {T : Language S} {M : CwF.{o,h,t,s}}
  {n m k l : Nat} {B : Base T n} {Γ : Ctx S n m} {A : Ty S n m}
  {a b : Tm S n m} {U : Base T k} {ρ : PSub S n k}

/-- Old comparison steps survive arbitrary ordinary substitutions and
any base map. A substituted variable may introduce additional steps. -/
theorem Step.reindex (r : Step B a b) (e : BaseMap B U ρ) (σ : TSub S k m l) :
    Step U ((a.ps ρ).sub σ) ((b.ps ρ).sub σ) := by
  induction r with
  | pi =>
    rw [Tm.mixed, TSub.ps_one, Tm.inst_sub]
    exact .pi
  | ext =>
    rw [Tm.point_ps, Tm.point_sub]
    exact .ext
  | fstPair => exact .fstPair
  | sndPair => exact .sndPair
  | left h => exact .left (e.holds h)
  | right h => exact .right (e.holds h)
  | app _ ih => exact .app ih
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | eval _ ih => exact .eval ih

namespace Coordinates
variable {D : Coordinates T M} {X Y : Context T}

def Tracks (D : Coordinates T M) (f : Arrow Y X) (u : M.Hom (D.obj Y) (D.obj X)) :=
  ∀ x : Value X, ∃ y : Value Y, y.expr = f.tm x.expr ∧ y.tp = f.ty x.tp ∧
    M.subTm (D.val x) u = D.val y

def TracksTypes (D : Coordinates T M) (f : Arrow Y X) (u : M.Hom (D.obj Y) (D.obj X)) :=
  ∀ A : Code X, ∃ C : Code Y, C.expr = f.ty A.expr ∧ M.subTy (D.ty A) u = D.ty C

theorem TreeIndependent.pull (h : D.TreeIndependent) {f : Arrow Y X}
    {u : M.Hom (D.obj Y) (D.obj X)} (r : D.Tracks f u) (x : Value X) :
    M.subTm (D.val x) u = D.val (x.pull f) := by
  obtain ⟨y,p,q,k⟩ := r x
  exact k.trans (h.tmRaw p q)

theorem TreeIndependent.pullType (h : D.TreeIndependent) {f : Arrow Y X}
    {u : M.Hom (D.obj Y) (D.obj X)} (r : D.TracksTypes f u) (A : Code X) :
    M.subTy (D.ty A) u = D.ty (A.pull f) := by
  obtain ⟨C,p,k⟩ := r A
  exact k.trans (h.tyRaw p)

structure Faces (D : Coordinates T M) where
  incl : ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {p} (w : WFContext B Γ)
    (h : Form B.cube p), M.Hom (D.obj (fiber (w.weaker h))) (D.obj (fiber w))
  restrict : ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {p} (w : WFContext B Γ)
    (h : Form B.cube p), D.Tracks (inclusion w h) (incl w h)
  empty : ∀ {n m} {B : Base T n} {Γ : Ctx S n m}, Holds B .bot → ∀ (w : WFContext B Γ)
    (x y : M.Tm (D.obj (fiber w))), M.tp x = M.tp y → x = y
  separated : ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {p q} (u : Holds B (.disj p q))
    (w : WFContext B Γ) (x y : M.Tm (D.obj (fiber w))), M.tp x = M.tp y →
    M.subTm x (incl w (leftForm u)) = M.subTm y (incl w (leftForm u)) →
    M.subTm x (incl w (rightForm u)) = M.subTm y (incl w (rightForm u)) → x = y

theorem Faces.onFace (F : D.Faces) (w : WFContext B Γ) {p} (h : Form B.cube p)
    (x : HasType B Γ a A) :
    ∃ y : HasType (B.add p) Γ a A, M.subTm (D.val (sectionAt w x)) (F.incl w h) =
      D.val (sectionAt (w.weaker h) y) := by
  obtain ⟨⟨b,C,y⟩,r,s,t⟩ := F.restrict w h (sectionAt w x)
  change Tm S n m at b
  change Ty S n m at C
  change HasType (B.add p) Γ b C at y
  have rb : b = a := r.trans ((Tm.sub_id _).trans (Tm.ps_id _))
  have rc : C = A := s.trans ((Ty.sub_id _).trans (Ty.ps_id _))
  subst b C
  exact ⟨y,t⟩

/-- The only type comparison needed for the separation argument is on
the *types* of observations, before identifying the observations. -/
def CommonFiber (D : Coordinates T M) :=
  ∀ {X} {x y : Value X}, x.expr = y.expr → x.tp = y.tp → M.tp (D.val x) = M.tp (D.val y)

theorem Faces.localLaws (F : D.Faces) (c : D.CommonFiber) (r : D.Computes) : D.Local := by
  refine ⟨r, ?_, ?_⟩
  · intro _ _ _ _ _ u _ x y w
    exact F.empty u w _ _ (c rfl rfl)
  · intro _ _ B Γ a _ _ u l j A x y w
    have onPart {p} (h : Form B.cube p) (i : D.AtTerm (B.add p) Γ a) :
        M.subTm (D.val (sectionAt w x)) (F.incl w h) =
          M.subTm (D.val (sectionAt w y)) (F.incl w h) := by
      obtain ⟨v,k⟩ := F.onFace w h x
      obtain ⟨z,t⟩ := F.onFace w h y
      exact k.trans ((i v z _).trans t.symm)
    exact F.separated u w _ _ (c rfl rfl) (onPart _ l) (onPart _ j)

end Coordinates
end RSTT.Descent
