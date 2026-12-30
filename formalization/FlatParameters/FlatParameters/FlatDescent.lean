import FlatParameters.FiberDescent
import FlatParameters.FlatProduct
import FlatParameters.FiberComparison.Transpose

/-! A family of comparisons on introduced points suffices. The let rule
has the dependent fiber comparison itself as its motive. -/
namespace RSTT.FlatParameters.Descent
open TT LICS.Mode
variable {Γ : Env} {a b c f g t : Expr} {i j : Nat}

theorem onPoints (ha : Judges (Γ.lock flat) a (.univ i))
    (hb : Judges (Γ.bind (.one .flat a)) b (.univ j))
    (ht : Judges (Γ.snoc flat a) t (branch b)) :
    Judges Γ (FlatPi.lam a t) (.bind .pi (.one .flat a) b) := by
  let w := Expr.one .flat a
  have e : RenOK Γ (Γ.bind w) Nat.succ := RenOK.weak
  have r := hb.ren (e.under (μ:=plain))
  rw [rename_succ] at r
  have k := FlatPi.insert ht w
  rw [ren_branch] at k
  have v := Judges.letFlat (LICS.Mode.refl plain) (ha.wkLock w) r k (.here (a:=w))
  change Judges _ _ (Expr.subst 0 (.var 0) (rename (up Nat.succ) b)) at v
  have d : replaceAt 0 (.var 0) ∘ up Nat.succ = Expr.var := by
    funext m; cases m <;> simp [Function.comp_apply, up, replaceAt]
  rw [← sub_replace,ren_sub,d,sub_id] at v
  exact .lam (.flat ha) v

def flatPoint (a b f g : Expr) :=
  point (.one .flat (a.wk 0)) (.one .flat (b.wk 0))
    (.one .mapFlat (f.wk 0)) (.one .mapFlat (g.wk 0)) (.var 0)

theorem onBox (a b f g : Expr) : branch (flatPoint a b f g) =
    equivType (FlatFiber.right (a.wk 0) (f.wk 0) (.var 0))
      (FlatFiber.right (b.wk 0) (g.wk 0) (.var 0)) := by
  have d (x : Expr) : sub boxTop (x.wk 0) = x.wk 0 := branch_wk x
  simp only [branch, flatPoint, sub_point, sub, d]
  rfl

def glue (i : Nat) (a b c f g t : Expr) :=
  apply i (.one .flat a) (.one .flat b) (.one .flat c)
    (.one .mapFlat f) (.one .mapFlat g) (FlatPi.lam c t)

theorem glueTyped (ha : Judges (Γ.lock flat) a (.univ i))
    (hb : Judges (Γ.lock flat) b (.univ i)) (hc : Judges (Γ.lock flat) c (.univ i))
    (hf : Judges (Γ.lock flat) f (a.fn c)) (hg : Judges (Γ.lock flat) g (b.fn c))
    (ht : Judges (Γ.snoc flat c) t
      (equivType (FlatFiber.right (a.wk 0) (f.wk 0) (.var 0))
        (FlatFiber.right (b.wk 0) (g.wk 0) (.var 0)))) :
    Judges Γ (glue i a b c f g t) (equivType (.one .flat a) (.one .flat b)) := by
  refine applyTyped (.flat ha) (.flat hb) (.flat hc) (.mapFlat hf) (.mapFlat hg) ?_
  apply onPoints (b:=flatPoint a b f g) (j:=i) hc
  · have l := fiberTyped ((Judges.flat ha).wk (.one .flat c))
      ((Judges.flat hc).wk (.one .flat c)) ((Judges.mapFlat hf).wkFn (.one .flat c)) .here
    have r := fiberTyped ((Judges.flat hb).wk (.one .flat c))
      ((Judges.flat hc).wk (.one .flat c)) ((Judges.mapFlat hg).wkFn (.one .flat c)) .here
    have e := equivTyped l r
    simp only [Nat.max_self] at e
    exact e
  · rw [onBox]; exact ht

end RSTT.FlatParameters.Descent
