import Foundation.Semantics.Descent.Cut
import Foundation.RSTT.Ordinary.Derived.Sigma

/-!
# Derived congruences

Each proof substitutes into a well-typed generic operation. The dependent
pair case needs a telescope of length two. Only one variable at a time is
needed for application since the argument type is independent of the
function.
-/
namespace RSTT.Descent
open Ordinary Semantics Classifying
universe o h t s
variable {S : Signature} {T : Language S} {M : CwF.{o,h,t,s}}
  {n m : Nat} {B : Base T n} {Γ : Ctx S n m} {A C P : Ty S n m}
  {a b c : Tm S n m}

namespace Coordinates
variable {D : Coordinates T M}

variable {F : Ty S n (m+1)} {f g a' b' : Tm S n m}

theorem cancelTy (E : Ty S n m) (u : Tm S n m) :
    (E.sub TSub.shift).sub (TSub.one u) = E :=
  (Ty.sub_comp _ _ _).trans E.sub_id

theorem cancelTm (v u : Tm S n m) : (v.sub TSub.shift).sub (TSub.one u) = v :=
  (Tm.sub_comp _ _ _).trans v.sub_id

namespace Coherent
variable (L : D.Coherent)
include L

theorem reflEq (e : TmEq B Γ a b A) (h : D.TermEq B Γ a b A) :
    D.TermEq B Γ (.refl a) (.refl b) (.path A a a) := by
  let w := Derivation.snoc e.regular.ctx e.regular.out.1
  have k := L.one e h (.introId (.var w 0))
  change D.TermEq _ _ _ _ (.path ((A.sub TSub.shift).sub (TSub.one a)) a a) at k
  rw [cancelTy] at k
  exact k

theorem fstEq (e : TmEq B Γ a b (.sigma A F)) (h : D.TermEq B Γ a b (.sigma A F)) :
    D.TermEq B Γ (.fst a) (.fst b) A := by
  let w := Derivation.snoc e.regular.ctx e.regular.out.1
  have k := L.one e h (.fst (.var w 0))
  change D.TermEq _ _ _ _ ((A.sub TSub.shift).sub (TSub.one a)) at k
  rw [cancelTy] at k
  exact k

theorem sndEq (e : TmEq B Γ a b (.sigma A F)) (h : D.TermEq B Γ a b (.sigma A F)) :
    D.TermEq B Γ (.snd a) (.snd b) (F.sub (TSub.one (.fst a))) := by
  let w := Derivation.snoc e.regular.ctx e.regular.out.1
  have k := L.one e h (.snd (.var w 0))
  change D.TermEq _ _ _ _ (((F.sub (TSub.lift TSub.shift)).sub
    (TSub.one (.fst (.var 0)))).sub (TSub.one a)) at k
  have m₁ : TSub.comp (TSub.lift TSub.shift) (TSub.comp (TSub.one (.fst (.var 0))) (TSub.one a))
      = TSub.one (.fst a) := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [Ty.sub_comp, Ty.sub_comp, m₁] at k
  exact k

theorem evalEq {I : Cube S} {φ ψ : Shape I} {P : Ty S (n+1) m} {u : Tm S (n+1) m}
    {s : Point S n} (e : TmEq B Γ f g (.ext φ ψ P u)) (t : Typed B.cube s I)
    (p : Holds B (ψ.atPoint s)) (h : D.TermEq B Γ f g (.ext φ ψ P u)) :
    D.TermEq B Γ (.eval f s) (.eval g s) (P.ps (.single s)) := by
  let w := Derivation.snoc e.regular.ctx e.regular.out.1
  have k := L.one e h ((Derivation.var w 0).extApp t p)
  change D.TermEq _ _ _ _ (((P.sub (TSub.ps .weaken TSub.shift)).ps
    (.single s)).sub (TSub.one f)) at k
  rw [← Ty.point_sub, cancelTy] at k
  exact k

theorem pairEq (p : IsType B Γ A) (q : IsType B (Γ.snoc A) F)
    (u : TmEq B Γ a a' A) (v : TmEq B Γ b b' (F.sub (TSub.one a)))
    (h : D.TermEq B Γ a a' A) (i : D.TermEq B Γ b b' (F.sub (TSub.one a))) :
    D.TermEq B Γ (.pair a b) (.pair a' b') (.sigma A F) := by
  let r := (Related.single u.regular.ctx u).snoc q v
  have k := L.cut r ((L.single h).snoc i) (Derivation.sigmaF p q).pairFields
  rw [Ty.sub_comp] at k
  change D.TermEq _ _ _ _ ((Ty.sigma A F).sub Tm.var) at k
  rw [Ty.sub_id] at k
  exact k

theorem appEq (u : TmEq B Γ f g (.pi A F)) (v : TmEq B Γ a b A)
    (h : D.TermEq B Γ f g (.pi A F)) (i : D.TermEq B Γ a b A) :
    D.TermEq B Γ (.app f a) (.app g b) (F.sub (TSub.one a)) := by
  let w := Derivation.snoc u.regular.ctx u.regular.out.1
  have k := L.one u h (.app (.var w 0) (v.regular.out.2.1.weaken w))
  change D.TermEq _ _ (.app f ((a.sub TSub.shift).sub (TSub.one f)))
    (.app g ((a.sub TSub.shift).sub (TSub.one g))) (((F.sub (TSub.lift TSub.shift)).sub
    (TSub.one (a.sub TSub.shift))).sub (TSub.one f)) at k
  rw [cancelTm, cancelTm, ← Ty.inst_sub, cancelTy] at k
  have j := L.one v i (u.regular.out.2.2.etaBody (.snoc v.regular.ctx v.regular.out.1))
  change D.TermEq _ _ (.app ((g.sub TSub.shift).sub (TSub.one a)) a)
    (.app ((g.sub TSub.shift).sub (TSub.one b)) b) _ at j
  rw [cancelTm, cancelTm] at j
  exact fun t x y => (k t x (.app u.regular.out.2.2 v.regular.out.2.1)).trans (j _ _ y)

end Coherent

end Coordinates
end RSTT.Descent
