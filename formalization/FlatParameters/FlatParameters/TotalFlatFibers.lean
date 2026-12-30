import FlatParameters.TotalBox
import FlatParameters.CubeTests

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 33000
set_option maxHeartbeats 8900000

namespace TotalContraction
open Script TotalReflection

open Detection
variable {Γ : Env} {n : Nat} {a b f y p : Expr}

def onFlat (a b f : Expr) := FlatPi.pi b (contraction (fiber (a.wk 0) (f.wk 0) (.var 0)))
theorem sub_onFlat (s : Sub) (a b f : Expr) :
    sub s (onFlat a b f) = onFlat (sub s a) (sub s b) (sub s f) := by
  simp only [onFlat,FlatPi.sub_pi,sub_contraction,sub_fiber,sub_wk,sub]; rfl

theorem lockWitness (hp : Judges Γ p (onFlat a b f)) (w : Expr) (μ : LICS.Mode := .plain) :
    Judges (Γ.snoc μ w) (p.wk 0) (onFlat (a.wk 0) (b.wk 0) (f.wk 0)) := by
  have k : Judges (Γ.snoc μ w) (p.wk 0) ((onFlat a b f).wk 0) := by
    rw [← rename_succ,← rename_succ]; exact hp.ren RenOK.weak
  simp only [wk_subst,sub_onFlat] at k ⊢
  exact k

section
variable (hn : n ≤ 1) (detect : Detects n)
  (ha : Judges (Γ.lock .flat) a (.univ n)) (hb : Judges (Γ.lock .flat) b (.univ n))
  (hf : Judges (Γ.lock .flat) f (a.fn b)) (hp : Judges Γ p (onFlat a b f))
include hn detect ha hb hf hp

theorem onBox (hy : Judges (Γ.lock .flat) y b) :
    ∃ v, Judges Γ v (contraction (FlatFiber.right a f y)) := by
  have h := FlatPi.appTyped (contractionTyped (fiberAtTop ha hb hf)) hp hy
  rw [← sub_replace,sub_contraction,sub_fiber,sub_replace,Expr.sub_wk,sub_replace,Expr.sub_wk] at h
  have u := fiberTyped ha hb hf hy
  rw [Nat.max_self] at u
  obtain ⟨_,z⟩ := flatContract hn detect u h
  have l := FlatFiber.leftTyped ha hb hf hy
  have r := FlatFiber.rightTyped ha hb hf hy
  have e := boxedEquivTyped ha hb hf hy
  exact ⟨_,moveTyped l r e.fst (equivProof e) z⟩

theorem onValue {z : Expr} (hz : Judges Γ z (.one .flat b)) :
    ∃ k, Judges Γ k (contraction (FlatParameters.fiber (.one .flat a) (.one .mapFlat f) z)) := by
  let w := Expr.one .flat b
  have m : Judges (Γ.bind w) (flatBody a f) (.univ (max n n)) :=
    contractionTyped (fiberTyped ((Judges.flat ha).wk w) ((Judges.flat hb).wk w)
      ((Judges.mapFlat hf).wkFn w) .here)
  obtain ⟨_,k⟩ := onBox hn detect (ha.wkLock b .flat) (hb.wkLock b .flat) (hf.lockFn b .flat)
    (lockWitness hp b .flat) (Judges.top (LICS.Mode.bottom _))
  rw [← branchBody] at k
  rw [← instBody]
  exact ⟨_,Judges.letFlat (LICS.Mode.refl .plain) hb m k hz⟩

theorem zero : ∃ k, Judges Γ k (Detection.test 0 a b f) := by
  let w := Expr.one .flat b
  obtain ⟨_,h⟩ := onValue hn detect (ha.wkLock w) (hb.wkLock w) (hf.lockFn w)
    (lockWitness hp w) .here
  exact ⟨_,.lam (.flat hb) h⟩

end

end TotalContraction
end RSTT.FlatParameters.Derivation
