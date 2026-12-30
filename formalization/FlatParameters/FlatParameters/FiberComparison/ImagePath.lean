import FlatParameters.FiberComparison.Change

/-! Lifting a path between images through an equivalence. The chosen
contraction in a fiber supplies a path between two points, projecting
to the path on the domain. -/
namespace RSTT.FlatParameters
open TT
variable {Γ : Env} {a b f x y u z p q : Expr} {i j : Nat}

def connect (i : Nat) (a f p y u z : Expr) :=
  let h := Expr.one .snd (.two .app p y)
  let d := fiber a f y
  concat i d u (chosen p y) z (reverse i d (chosen p y) u (.two .app h u)) (.two .app h z)

theorem sub_connect (s : Sub) (i : Nat) (a f p y u z : Expr) :
    sub s (connect i a f p y u z) =
      connect i (sub s a) (sub s f) (sub s p) (sub s y) (sub s u) (sub s z) := by
  simp only [connect, chosen, concat_sub, sub_fiber, reverse_sub, sub]

theorem connectTyped (hw : Judges Γ (fiber a f y) (.univ i))
    (hp : Judges Γ p (invertible a b f)) (hy : Judges Γ y b)
    (hu : Judges Γ u (fiber a f y)) (hz : Judges Γ z (fiber a f y)) :
    Judges Γ (connect i a f p y u z) (.two .ident u z) := by
  have c := Judges.fst (contracts hp hy)
  exact hw.concat hu c hz (hw.reverse c hu (fiberLaw hp hy hu)) (fiberLaw hp hy hz)

theorem connectSelf (hw : Judges Γ (fiber a f y) (.univ i))
    (hp : Judges Γ p (invertible a b f)) (hy : Judges Γ y b)
    (hu : Judges Γ u (fiber a f y)) :
    Judges Γ (redoLaw i (fiber a f y) (chosen p y) u (.two .app (.one .snd (.two .app p y)) u))
      (.two .ident (connect i a f p y u u) (.one .refl u)) :=
  redoLawTyped hw (.fst (contracts hp hy)) hu (fiberLaw hp hy hu)

theorem convWk {x y : Expr} (h : Conv x y) : Conv (x.wk 0) (y.wk 0) := by
  rw [← rename_succ, ← rename_succ]
  exact h.ren _

theorem convAct {x' q' : Expr} (j : Nat) (a f y : Expr) (h : Conv x x') (k : Conv q q') :
    Conv (actPath j a f x y q) (actPath j a f x' y q') := by
  have v : Conv (.two .app f x) (.two .app f x') := .two (.refl _) h
  exact .two (.two (.two (.two (.two (.refl _) h)
    (.bind (.refl _) (.bind (.two (convWk h) (.refl _))
      (convWk (.two (convWk v) (.refl _)))))) (.one v)) (.refl _)) k

theorem convRev {y' q' : Expr} (i : Nat) (a x : Expr) (h : Conv y y') (k : Conv q q') :
    Conv (reverse i a x y q) (reverse i a x y' q') :=
  .two (.two (.refl _) h) k

namespace Image

def imagePath (j : Nat) (a f x y : Expr) :=
  Expr.bind .lam (.two .ident x y) (actPath j (a.wk 0) (f.wk 0) (x.wk 0) (y.wk 0) (.var 0))

def readPath (i : Nat) (a f y x z q : Expr) :=
  let d := fiber a f (.two .app f y)
  reverse i a y x (actPath i d (project a f y) (canonical a f y) z q)

def pull (i j : Nat) (a f p x y q : Expr) :=
  let v := Expr.two .app f y
  let z := Expr.pack (fiber a f v) x q
  readPath i a f y (.one .fst z) z (connect (max i j) a f p v (canonical a f y) z)

def inversePath (i j : Nat) (a f p x y : Expr) :=
  Expr.bind .lam (.two .ident (.two .app f x) (.two .app f y))
    (pull i j (a.wk 0) (f.wk 0) (p.wk 0) (x.wk 0) (y.wk 0) (.var 0))

theorem sub_imagePath (s : Sub) (j : Nat) (a f x y : Expr) :
    sub s (imagePath j a f x y) = imagePath j (sub s a) (sub s f) (sub s x) (sub s y) := by
  simp only [imagePath, sub, sub_actPath, sub_wk]; rfl

theorem sub_readPath (s : Sub) (i : Nat) (a f y x z q : Expr) :
    sub s (readPath i a f y x z q) =
      readPath i (sub s a) (sub s f) (sub s y) (sub s x) (sub s z) (sub s q) := by
  simp only [readPath, sub_actPath, reverse_sub, project, canonical, sub, sub_fiber]; rfl

theorem sub_pull (s : Sub) (i j : Nat) (a f p x y q : Expr) :
    sub s (pull i j a f p x y q) =
      pull i j (sub s a) (sub s f) (sub s p) (sub s x) (sub s y) (sub s q) := by
  simp only [pull, sub_readPath, sub_connect, canonical, sub_fiber, sub]

theorem sub_inversePath (s : Sub) (i j : Nat) (a f p x y : Expr) :
    sub s (inversePath i j a f p x y) =
      inversePath i j (sub s a) (sub s f) (sub s p) (sub s x) (sub s y) := by
  simp only [inversePath, sub, sub_pull, sub_wk]; rfl

theorem beta (j : Nat) (a f x y q : Expr) :
    Conv (.two .app (imagePath j a f x y) q) (actPath j a f x y q) := by
  apply Conv.trans .beta
  rw [← sub_replace, sub_actPath]
  simp only [sub_replace, Expr.sub_wk]; exact .refl _

theorem inverseBeta (i j : Nat) (a f p x y q : Expr) :
    Conv (.two .app (inversePath i j a f p x y) q) (pull i j a f p x y q) := by
  apply Conv.trans .beta
  rw [← sub_replace, sub_pull]
  simp only [sub_replace, Expr.sub_wk]; exact .refl _

theorem readRefl (i : Nat) (a f y : Expr) :
    Conv (readPath i a f y (.one .fst (canonical a f y)) (canonical a f y) (.one .refl (canonical a f y))) (.one .refl y) :=
  .trans (convRev i a y .fst (.trans (actPathRefl _ _ _ _) (.one (.trans .beta .fst))))
    (reverseRefl _ _ _)

section
variable (ha : Judges Γ a (.univ i)) (hb : Judges Γ b (.univ j)) (hf : Judges Γ f (a.fn b))
include ha hb hf

theorem mapTyped (hx : Judges Γ x a) (hy : Judges Γ y a) :
    Judges Γ (imagePath j a f x y)
      ((Expr.two .ident x y).fn (.two .ident (.two .app f x) (.two .app f y))) := by
  let d := Expr.two .ident x y
  exact .lam (.ident ha hx hy)
    (actPathTyped (ha.wk d) (hx.wk d) (hy.wk d) (Judges.here (a:=d)) (hb.wk d) (hf.wkFn d))

theorem canonicalTyped (hy : Judges Γ y a) :
    Judges Γ (canonical a f y) (fiber a f (.two .app f y)) :=
  pairFiber ha hb hf (hf.applyFn hy) hy (.refl (hf.applyFn hy))

theorem readTyped (hy : Judges Γ y a) (hz : Judges Γ z (fiber a f (.two .app f y)))
    (hq : Judges Γ q (.two .ident (canonical a f y) z)) :
    Judges Γ (readPath i a f y (.one .fst z) z q) (.two .ident (.one .fst z) y) := by
  have m := fiberTyped ha hb hf (hf.applyFn hy)
  have w := canonicalTyped ha hb hf hy
  have t : Judges Γ (project a f y) ((fiber a f (.two .app f y)).fn a) :=
    .lam m (.fst (Judges.here (a:=fiber a f (.two .app f y))))
  have k := actPathTyped m w hz hq ha t
  have e := k.conv (.ident ha hy (.fst hz)) (.two (.trans .beta .fst) .beta)
  exact ha.reverse hy (.fst hz) e

theorem pullTyped (hp : Judges Γ p (invertible a b f)) (hx : Judges Γ x a) (hy : Judges Γ y a)
    (hq : Judges Γ q (.two .ident (.two .app f x) (.two .app f y))) :
    Judges Γ (pull i j a f p x y q) (.two .ident x y) := by
  have m := fiberTyped ha hb hf (hf.applyFn hy)
  have z := pairFiber ha hb hf (hf.applyFn hy) hx hq
  have t := connectTyped m hp (hf.applyFn hy) (canonicalTyped ha hb hf hy) z
  have v := readTyped ha hb hf hy z t
  have c := v.conv (.ident ha hx hy) (.two .fst (.refl _))
  exact c

theorem inverseTyped (hp : Judges Γ p (invertible a b f)) (hx : Judges Γ x a) (hy : Judges Γ y a) :
    Judges Γ (inversePath i j a f p x y)
      ((Expr.two .ident (.two .app f x) (.two .app f y)).fn (.two .ident x y)) := by
  let d := Expr.two .ident (.two .app f x) (.two .app f y)
  exact .lam (.ident hb (hf.applyFn hx) (hf.applyFn hy))
    (pullTyped (ha.wk d) (hb.wk d) (hf.wkFn d) (wkInvertible hp d)
      (hx.wk d) (hy.wk d) (Judges.here (a:=d)))

end
end Image
end RSTT.FlatParameters
