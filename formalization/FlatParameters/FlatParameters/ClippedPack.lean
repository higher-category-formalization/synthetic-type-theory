import FlatParameters.ClippedShape

/-! A clipped first coordinate and an explicit proof of its bound.
The extension term prepends the clipped coordinate to the dependent
tail. All operations commute with simultaneous substitution. -/
namespace RSTT.FlatParameters.Probes.Clipped
open TT Probes.Descent Threshold Points Transpose
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

variable {Γ : Env} {u x y z : Expr} {n : Nat}


def minAt (x u : Expr) := evaluate (.basic .meet) x u

theorem minTyped (hx : Judges Γ x eye) (hu : Judges Γ u eye) :
    Judges Γ (minAt x u) eye := ((Judges.basic .meet).applyFn hx).applyFn hu

def assocAt (x u : Expr) := Expr.two .app (evaluate (.basic .meetAssoc) x u) u

theorem assocTyped (hx : Judges Γ x eye) (hu : Judges Γ u eye) :
    Judges Γ (assocAt x u) (.two .ident (minAt (minAt x u) u) (minAt x (minAt u u))) := by
  have k : Judges (span 2) (assocAt (.var 1) (.var 0))
      (.two .ident (minAt (minAt (.var 1) (.var 0)) (.var 0))
        (minAt (.var 1) (minAt (.var 0) (.var 0)))) :=
    (((Judges.basic .meetAssoc).app (coordinate (by decide))).app (coordinate (by decide))).app
      (coordinate (by decide))
  exact k.replace (extendAt (extendAt (start Γ) hx) hu)

def bounded (x u : Expr) :=
  concat 0 eye (minAt (minAt x u) u) (minAt x (minAt u u)) (minAt x u) (assocAt x u)
    (.two .ap (.two .app (.basic .meet) x) (.two .app (.basic .leSelf) u))

theorem boundedTyped (hx : Judges Γ x eye) (hu : Judges Γ u eye) :
    Judges Γ (bounded x u) (below (minAt x u) u) :=
  (Judges.basic .interval).concat (minTyped (minTyped hx hu) hu)
    (minTyped hx (minTyped hu hu)) (minTyped hx hu) (assocTyped hx hu)
    (((Judges.basic .meet).applyFn hx : Judges Γ _ (eye.fn eye)).ap (minTyped hu hu) hu (leSelf hu))

theorem sub_bounded (s : Sub) (x u : Expr) :
    sub s (bounded x u) = bounded (sub s x) (sub s u) := by
  simp only [bounded,concat_sub,minAt,assocAt,evaluate,sub]

def prepend (n : Nat) (u x t : Expr) :=
  Expr.pack (sectionType (n+1) u) (minAt x u)
    (.pack (tailType n u (minAt x u)) t (bounded x u))

theorem prependTyped (hu : Judges Γ u eye) (hx : Judges Γ x eye)
    (hz : Judges Γ z (sectionType n (minAt x u))) :
    Judges Γ (prepend n u x z) (sectionType (n+1) u) := by
  have a := minTyped hx hu
  have b : Judges Γ (tailType n u (minAt x u)) (.univ 0) :=
    .sigma (sectionTyped n a) ((belowTyped a hu).wk _)
  refine .pack (sectionTyped (n+1) hu) a ?_
  change Judges Γ _ (Expr.subst 0 (minAt x u) (tailType n (u.wk 0) (.var 0)))
  rw [at_head]
  refine .pack b hz ?_
  rw [Expr.sub_wk]
  exact boundedTyped hx hu

theorem sub_prepend (s : Sub) (n : Nat) (u x t : Expr) :
    sub s (prepend n u x t) = prepend n (sub s u) (sub s x) (sub s t) := by
  simp only [prepend,sub,sub_sectionType,sub_tailType,sub_bounded,minAt,evaluate]

def push (n : Nat) (u x : Expr) :=
  Expr.bind .lam (sectionType n (minAt x u)) (prepend n (u.wk 0) (x.wk 0) (.var 0))

theorem sub_push (s : Sub) (n : Nat) (u x : Expr) :
    sub s (push n u x) = push n (sub s u) (sub s x) := by
  simp only [push,sub,sub_sectionType,sub_prepend,sub_wk,minAt,evaluate]
  rfl

theorem pushTyped (n : Nat) (hu : Judges Γ u eye) (hx : Judges Γ x eye) :
    Judges Γ (push n u x) ((sectionType n (minAt x u)).fn (sectionType (n+1) u)) := by
  have a := minTyped hx hu
  let S := sectionType n (minAt x u)
  have h := Judges.here (Γ:=Γ) (a:=sectionType n (minAt x u))
  rw [wk_sectionType] at h
  unfold Expr.fn
  rw [wk_sectionType]
  exact .lam (sectionTyped n a) (prependTyped (hu.wk S) (hx.wk S) h)

theorem pushBeta (n : Nat) (u x t : Expr) :
    Conv (.two .app (push n u x) t) (prepend n u x t) := by
  apply Conv.trans .beta
  rw [← sub_replace,sub_prepend,sub_replace (u.wk 0),sub_replace (x.wk 0),
    Expr.sub_wk,Expr.sub_wk]
  exact .refl _

end RSTT.FlatParameters.Probes.Clipped
