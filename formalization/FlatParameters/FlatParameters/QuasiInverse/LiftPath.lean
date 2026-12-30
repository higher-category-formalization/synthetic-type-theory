import FlatParameters.Cancellation

/-! From a quasi-inverse (g,l,r), lift a path from g u to g v
to a path from u to v. The left homotopy will later supply the
path on the domain side. No coherence between l and r is required. -/
namespace RSTT.FlatParameters
open TT
variable {Γ : Env} {a b f g l r p q u v x y z : Expr} {i j : Nat}

theorem wkHomotopy {t : Expr} (hl : Judges Γ t (homotopyId a g f)) (b : Expr) :
    Judges (Γ.bind b) (t.wk 0) (homotopyId (a.wk 0) (g.wk 0) (f.wk 0)) := by
  rw [← wk_homotopyId]
  exact hl.wk b

theorem alongHomotopy {t : Expr} (hl : Judges Γ t (homotopyId a g f)) (b x : Expr) :
    Judges (along Γ b x) (shift2 t) (homotopyId (shift2 a) (shift2 g) (shift2 f)) :=
  wkHomotopy (wkHomotopy hl b) _

namespace QuasiInverse

def liftPath (j : Nat) (a b f g r u v p : Expr) :=
  let w := twice f g u
  let w' := twice f g v
  let d := reverse j b w u (.two .app r u)
  let e := actPath j a f (.two .app g u) (.two .app g v) p
  concat j b u w' v (concat j b u w w' d e) (.two .app r v)

def liftLoop (j : Nat) (a b f g r u : Expr) :=
  Expr.bind .lam (.two .ident (.two .app g u) (.two .app g u))
    (liftPath j (a.wk 0) (b.wk 0) (f.wk 0) (g.wk 0) (r.wk 0) (u.wk 0) (u.wk 0) (.var 0))

def straighten (i j : Nat) (a b f g r u x p : Expr) :=
  let e := undo i a (.two .app g u) x p
  let k := Expr.two .ap (liftLoop j a b f g r u) (undoLaw i a (.two .app g u) x p)
  let h := redoLaw j b (twice f g u) u (.two .app r u)
  concat j (.two .ident u u) (liftPath j a b f g r u u e)
    (redo j b (twice f g u) u (.two .app r u)) (.one .refl u) k h

theorem sub_liftPath (s : Sub) (j : Nat) (a b f g r u v p : Expr) :
    sub s (liftPath j a b f g r u v p) =
      liftPath j (sub s a) (sub s b) (sub s f) (sub s g) (sub s r) (sub s u) (sub s v) (sub s p) := by
  simp only [liftPath, twice, concat_sub, reverse_sub, sub_actPath, sub]

theorem loopBeta (j : Nat) (a b f g r u p : Expr) :
    Conv (.two .app (liftLoop j a b f g r u) p) (liftPath j a b f g r u u p) := by
  apply Conv.trans .beta
  rw [← sub_replace, sub_liftPath]
  simp only [sub_replace, Expr.sub_wk]; exact .refl _

theorem concatFirst {p p' : Expr} (j : Nat) (b u v x q : Expr) (e : Conv p p') :
    Conv (concat j b u v x p q) (concat j b u v x p' q) :=
  .two (.two (.two (.refl _) e) (.refl _)) (.refl _)

theorem loopRefl (j : Nat) (a b f g r u : Expr) :
    Conv (liftPath j a b f g r u u (.one .refl (.two .app g u)))
      (redo j b (twice f g u) u (.two .app r u)) := by
  apply concatFirst
  exact Conv.trans (.two (.refl _) (actPathRefl _ _ _ _)) (concatRefl _ _ _ _ _)

section
variable (ha : Judges Γ a (.univ i)) (hb : Judges Γ b (.univ j))
    (hf : Judges Γ f (a.fn b)) (hg : Judges Γ g (b.fn a))
    (hr : Judges Γ r (homotopyId b f g))
include ha hb hf hg hr

theorem liftPathTyped (hu : Judges Γ u b) (hv : Judges Γ v b)
    (hp : Judges Γ p (.two .ident (.two .app g u) (.two .app g v))) :
    Judges Γ (liftPath j a b f g r u v p) (.two .ident u v) := by
  have w := hf.applyFn (hg.applyFn hu)
  have w' := hf.applyFn (hg.applyFn hv)
  have d := hb.reverse w hu (applyHomotopy hr hu)
  have e := actPathTyped ha (hg.applyFn hu) (hg.applyFn hv) hp hb hf
  exact hb.concat hu w' hv (hb.concat hu w w' d e) (applyHomotopy hr hv)

theorem liftLoopTyped (hu : Judges Γ u b) :
    Judges Γ (liftLoop j a b f g r u)
      ((Expr.two .ident (.two .app g u) (.two .app g u)).fn (.two .ident u u)) := by
  let d := Expr.two .ident (.two .app g u) (.two .app g u)
  have w := hg.applyFn hu
  exact .lam (.ident ha w w)
    (liftPathTyped (ha.wk d) (hb.wk d) (hf.wkFn d) (hg.wkFn d)
      (wkHomotopy hr d) (hu.wk d) (hu.wk d) (Judges.here (a:=d)))

theorem straightenTyped (hu : Judges Γ u b) (hx : Judges Γ x a)
    (hp : Judges Γ p (.two .ident (.two .app g u) x)) :
    Judges Γ (straighten i j a b f g r u x p) (.two .ident
      (liftPath j a b f g r u u (undo i a (.two .app g u) x p)) (.one .refl u)) := by
  have k := hg.applyFn hu
  have d := ha.concat k hx k hp (ha.reverse k hx hp)
  have e := (liftLoopTyped ha hb hf hg hr hu).ap d (.refl k) (undoLawTyped ha k hx hp)
  have w := hf.applyFn k
  have v := applyHomotopy hr hu
  have l := liftPathTyped ha hb hf hg hr hu hu d
  have z := hb.concat hu w hu (hb.reverse w hu v) v
  have m := Judges.ident hb hu hu
  have p' := e.conv (.ident m l z)
    (.two (loopBeta _ _ _ _ _ _ _ _) (.trans (loopBeta _ _ _ _ _ _ _ _) (loopRefl _ _ _ _ _ _ _)))
  exact m.concat l z (.refl hu) p' (redoLawTyped hb w hu v)

end
end QuasiInverse
end RSTT.FlatParameters
