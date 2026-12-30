import FlatParameters.PathMotive

/-! Two inverse laws for paths and a path action that computes at
reflexivity by J, independently of primitive ap. -/
namespace RSTT.FlatParameters
open TT
variable {Γ : Env} {a b x y f p : Expr} {i j : Nat}

def undo (i : Nat) (a x y p : Expr) :=
  concat i a x y x p (reverse i a x y p)
def redo (i : Nat) (a x y p : Expr) :=
  concat i a y x y (reverse i a x y p) p

def undoType (i : Nat) (a x y p : Expr) :=
  Expr.two .ident (undo i a x y p) (.one .refl x)
def redoType (i : Nat) (a x y p : Expr) :=
  Expr.two .ident (redo i a x y p) (.one .refl y)

def undoLaw (i : Nat) (a x y p : Expr) :=
  pathRec i a x (undoType i (shift2 a) (shift2 x) (.var 1) (.var 0))
    (.one .refl (.one .refl x)) y p
def redoLaw (i : Nat) (a x y p : Expr) :=
  pathRec i a x (redoType i (shift2 a) (shift2 x) (.var 1) (.var 0))
    (.one .refl (.one .refl x)) y p

theorem feedUndo (i : Nat) (a x y p : Expr) :
    sub (feed y p) (undoType i (shift2 a) (shift2 x) (.var 1) (.var 0)) =
      undoType i a x y p := by
  simp only [undoType, undo, concat_sub, reverse_sub, sub, feed0, feed1, feed2]

theorem feedRedo (i : Nat) (a x y p : Expr) :
    sub (feed y p) (redoType i (shift2 a) (shift2 x) (.var 1) (.var 0)) =
      redoType i a x y p := by
  simp only [redoType, redo, concat_sub, reverse_sub, sub, feed0, feed1, feed2]

section
variable (ha : Judges Γ a (.univ i)) (hx : Judges Γ x a)
    (hy : Judges Γ y a) (hp : Judges Γ p (.two .ident x y))
include ha hx hy hp

theorem undoTypeTyped : Judges Γ (undoType i a x y p) (.univ i) :=
  .ident (.ident ha hx hx) (ha.concat hx hy hx hp (ha.reverse hx hy hp)) (.refl hx)

theorem redoTypeTyped : Judges Γ (redoType i a x y p) (.univ i) :=
  .ident (.ident ha hy hy) (ha.concat hy hx hy (ha.reverse hx hy hp) hp) (.refl hy)

theorem undoLawTyped : Judges Γ (undoLaw i a x y p) (undoType i a x y p) := by
  have h := undoTypeTyped (alongLift ha a x) (alongLift hx a x)
    (alongPoint Γ a x) (alongPath Γ a x)
  have k : Conv (undo i a x x (.one .refl x)) (.one .refl x) :=
    .trans (.two (.refl _) (reverseRefl _ _ _)) (concatRefl _ _ _ _ _)
  have d := (Judges.refl (Judges.refl hx)).conv (undoTypeTyped ha hx hx (.refl hx))
    (.two k.symm (.refl _))
  rw [← feedUndo i a x y p]
  refine pathRecTyped ha hx h ?_ hy hp
  rw [feedUndo]; exact d

theorem redoLawTyped : Judges Γ (redoLaw i a x y p) (redoType i a x y p) := by
  have h := redoTypeTyped (alongLift ha a x) (alongLift hx a x)
    (alongPoint Γ a x) (alongPath Γ a x)
  have k : Conv (redo i a x x (.one .refl x)) (.one .refl x) :=
    .trans (concatRefl _ _ _ _ _) (reverseRefl _ _ _)
  have d := (Judges.refl (Judges.refl hx)).conv (redoTypeTyped ha hx hx (.refl hx))
    (.two k.symm (.refl _))
  rw [← feedRedo i a x y p]
  refine pathRecTyped ha hx h ?_ hy hp
  rw [feedRedo]; exact d

def actPath (j : Nat) (a f x y p : Expr) :=
  transport j a x (.two .ident ((Expr.two .app f x).wk 0) (.two .app (f.wk 0) (.var 0)))
    (.one .refl (.two .app f x)) y p

theorem actPathTyped (hb : Judges Γ b (.univ j)) (hf : Judges Γ f (a.fn b)) :
    Judges Γ (actPath j a f x y p) (.two .ident (.two .app f x) (.two .app f y)) := by
  have w := (hf.wkFn a).applyFn Judges.here
  have h := Judges.ident (hb.wk a) ((hf.applyFn hx).wk a) w
  have k := Judges.transport ha hx h (d:=.one .refl (.two .app f x)) ?_ hy hp
  · simp only [Expr.subst, Expr.sub_wk] at k; exact k
  · simp only [Expr.subst, Expr.sub_wk]; exact .refl (hf.applyFn hx)
end

theorem actPathRefl (j : Nat) (a f x : Expr) :
    Conv (actPath j a f x x (.one .refl x)) (.one .refl (.two .app f x)) := .ind

theorem sub_actPath (s : Sub) (j : Nat) (a f x y p : Expr) :
    sub s (actPath j a f x y p) =
      actPath j (sub s a) (sub s f) (sub s x) (sub s y) (sub s p) := by
  simp only [actPath, transport_sub, sub, sub_wk]; rfl

end RSTT.FlatParameters
