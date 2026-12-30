import FlatParameters.TotalZero

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 33000
set_option maxHeartbeats 8900000

namespace TotalContraction
open RelativeGluing (Map sub_Map mapping)
open GlueLift (applyGraph arrows atBase atSource atTarget atMap)

def onTotal (x a b f : Expr) :=
  invertible (Display.total x a) (Display.total x b) (projection x a b f)
def reverseTest (x a b f : Expr) := (onTotal x a b f).fn (.bind .pi x (testAt a b f))

theorem sub_reverseTest (s : Sub) (x a b f : Expr) :
    sub s (reverseTest x a b f) = reverseTest (sub s x) (sub s a) (sub s b) (sub s f) := by
  simp only [reverseTest,onTotal,sub_fn,sub,sub_invertible,Display.sub_total,
    sub_projection,sub_testAt]

theorem restrictPoints {Γ : Env} {n : Nat} {x a b f u : Expr} (hn : n ≤ 1)
    (hx : Judges (Γ.lock .flat) x (.univ n))
    (ha : Judges (Γ.lock .flat) a (x.fn (.univ 0)))
    (hb : Judges (Γ.lock .flat) b (x.fn (.univ 0)))
    (hf : Judges (Γ.lock .flat) f (Map x a b))
    (hu : Judges Γ u (onTotal x a b f)) :
    ∃ k, Judges Γ k (pointwise x a b f) := by
  have t : Judges Γ (TotalReflection.op n)
      (arrows n (reverseTest (.var 3) (.var 2) (.var 1) (.var 0))) := by
    have h : n = 0 ∨ n = 1 := by omega
    rcases h with rfl | rfl
    · exact TotalReflection.smallTyped Γ
    · exact TotalReflection.largeTyped Γ
  have k := applyGraph t hx.fromLock ha.fromLock hb.fromLock hf.fromLock
  rw [sub_reverseTest,sub,sub,sub,sub,atBase,GlueLift.atSource,atTarget,GlueLift.atMap] at k
  have p := Detection.addFlat (k.applyFn hu) x
  simp only [wk_subst,sub,sub_testAt] at p
  simp only [← wk_subst] at p
  have i : Judges ((Γ.snoc .flat x).lock .flat) (.var 0) (x.wk 0) := .top (LICS.Mode.bottom _)
  have g := p.app i.fromLock
  rw [← sub_replace] at g
  simp only [testAt,eachAt,sub_invertible,sub] at g
  simp only [sub_replace,Expr.sub_wk] at g
  exact ⟨_,FlatPi.lamTyped hx (testAtTyped ha hb hf) g⟩

end TotalContraction
end RSTT.FlatParameters.Derivation
