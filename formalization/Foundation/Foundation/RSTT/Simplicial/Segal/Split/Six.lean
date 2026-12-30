import Foundation.RSTT.Simplicial.Segal.Split.Cover

/-!
# The two six-leaf trees for RS 5.21

The output is a triple of actual points. The auxiliary comparison
witnesses below live in Lean, with no new symbols for max or min.
-/
namespace RSTT.Simplicial.Segal.Split
open RSTT RSTT.Ordinary RSTT.Simplicial
open RSTT.Simplicial.PrismRetract (triple)

variable {n m : Nat} {Ξ : CubeCtx sig n} {Φ Ψ Ω : TopeCtx sig n}
  {Γ : Ctx sig n m} {A : Ty sig n m} {a b f : Tm sig n m}
  {p q x y z s t u v w : Point sig n}

inductive Side | omit1 | omit2

def Side.index : Side → Fin 4
  | .omit1 => 1
  | .omit2 => 2

def Side.rim (k : Side) := Simplicial.horn 3 k.index

def Side.domain (k : Side) := pushoutProduct k.rim (simplex 3) horn₂₁ (simplex 2)

def small (x y z t : Point sig n) : Tree n :=
  .test y t (.leaf (triple x y z))
    (.test z t (.leaf (triple x t z)) (.leaf (triple x t t)))

def large (x y z s : Point sig n) : Tree n :=
  .test s y (.leaf (triple x y z))
    (.test s x (.leaf (triple x s z)) (.leaf (triple s s z)))

def six (k : Side) (x y z s t : Point sig n) : Tree n :=
  match k with
  | .omit1 => .test s x (small x y z t) (small s y z t)
  | .omit2 => .test z t (large x y z s) (large x y t s)

theorem fits (k : Side) (hx : Typed Ξ x interval) (hy : Typed Ξ y interval)
    (hz : Typed Ξ z interval) (hs : Typed Ξ s interval) (ht : Typed Ξ t interval) :
    Fits Ξ (six k x y z s t) := by
  cases k
  · have h (u : Point sig n) : Fits Ξ (small u y z t) :=
      ⟨hy, ht, trivial, hz, ht, trivial, trivial⟩
    exact ⟨hs, hx, h x, h s⟩
  · have h (w : Point sig n) : Fits Ξ (large x y w s) :=
      ⟨hs, hy, trivial, hs, hx, trivial, trivial⟩
    exact ⟨hz, ht, h z, h t⟩

inductive High (Ξ : CubeCtx sig n) (Φ : TopeCtx sig n) (x s : Point sig n) : Point sig n → Type
  | original : D Ξ Φ (le s x) → High Ξ Φ x s x
  | other : D Ξ Φ (le x s) → High Ξ Φ x s s

inductive Low (Ξ : CubeCtx sig n) (Φ : TopeCtx sig n) (z t : Point sig n) : Point sig n → Type
  | original : D Ξ Φ (le z t) → Low Ξ Φ z t z
  | other : D Ξ Φ (le t z) → Low Ξ Φ z t t

variable {x' z' u' w' : Point sig n}

def High.bounds : High Ξ Φ x s u → D Ξ Φ (le x u) × D Ξ Φ (le s u)
  | .original d => ⟨leRefl (leSides d.form).2, d⟩
  | .other d => ⟨d, leRefl (leSides d.form).2⟩

def Low.bounds : Low Ξ Φ z t w → D Ξ Φ (le w z) × D Ξ Φ (le w t)
  | .original d => ⟨leRefl (leSides d.form).1, d⟩
  | .other d => ⟨d, leRefl (leSides d.form).1⟩

def High.mono (a : High Ξ Φ x s u) (b : High Ξ Φ x' s u') (e : D Ξ Φ (le x x')) :
    D Ξ Φ (le u u') := by
  cases a with
  | original => exact leTrans e b.bounds.1
  | other => exact b.bounds.2

def Low.mono (a : Low Ξ Φ z t w) (b : Low Ξ Φ z' t w') (e : D Ξ Φ (le z z')) :
    D Ξ Φ (le w w') := by
  cases b with
  | original => exact leTrans a.bounds.1 e
  | other => exact a.bounds.2

def High.eq (a : High Ξ Φ x s u) (b : High Ξ Φ x' s u') (e : D Ξ Φ (.eq x x')) :
    D Ξ Φ (.eq u u') :=
  let h := leRefl (leSides a.bounds.1.form).1
  leAntisymm (a.mono b (.relCongrRight () e h)) (b.mono a (.relCongrLeft () e h))

def Low.eq (a : Low Ξ Φ z t w) (b : Low Ξ Φ z' t w') (e : D Ξ Φ (.eq z z')) :
    D Ξ Φ (.eq w w') :=
  let h := leRefl (leSides a.bounds.1.form).2
  leAntisymm (a.mono b (.relCongrRight () e h)) (b.mono a (.relCongrLeft () e h))

def High.wk (a : High Ξ Φ x s u) (r : Tope sig n) : High Ξ (r :: Φ) x s u := by
  cases a with
  | original d => exact .original (d.weaken _)
  | other d => exact .other (d.weaken _)

def Low.wk (a : Low Ξ Φ z t w) (r : Tope sig n) : Low Ξ (r :: Φ) z t w := by
  cases a with
  | original d => exact .original (d.weaken _)
  | other d => exact .other (d.weaken _)

inductive Output (Ξ : CubeCtx sig n) (Φ : TopeCtx sig n) (x y z s t : Point sig n) :
    Side → Point sig n → Type
  | one {u v w : Point sig n} : High Ξ Φ x s u → Low Ξ Φ y t v → Low Ξ Φ z t w →
      Output Ξ Φ x y z s t .omit1 (triple u v w)
  | two {u v w : Point sig n} : High Ξ Φ x s u → High Ξ Φ y s v → Low Ξ Φ z t w →
      Output Ξ Φ x y z s t .omit2 (triple u v w)

def smallOut (a : High Ξ Φ x s u) (zy : D Ξ Φ (le z y)) (h : Reach Ξ Φ (small u y z t) p) :
    Output Ξ Φ x y z s t .omit1 p := by
  cases h with
  | left yt h => cases h; exact .one a (.original yt) (.original (leTrans zy yt))
  | right ty h =>
    cases h with
    | left zt h => cases h; exact .one a (.other ty) (.original zt)
    | right tz h => cases h; exact .one a (.other ty) (.other tz)

def largeOut (c : Low Ξ Φ z t w) (yx : D Ξ Φ (le y x)) (h : Reach Ξ Φ (large x y w s) p) :
    Output Ξ Φ x y z s t .omit2 p := by
  cases h with
  | left sy h => cases h; exact .two (.original (leTrans sy yx)) (.original sy) c
  | right ys h =>
    cases h with
    | left sx h => cases h; exact .two (.original sx) (.other ys) c
    | right xs h => cases h; exact .two (.other xs) (.other ys) c

variable {k : Side}

def output (zy : D Ξ Φ (le z y)) (yx : D Ξ Φ (le y x)) (h : Reach Ξ Φ (six k x y z s t) p) :
    Output Ξ Φ x y z s t k p := by
  cases k with
  | omit1 =>
    cases h with
    | left d a => exact smallOut (.original d) zy a
    | right d a => exact smallOut (.other d) zy a
  | omit2 =>
    cases h with
    | left d a => exact largeOut (.original d) yx a
    | right d a => exact largeOut (.other d) yx a

theorem Output.typed (a : Output Ξ Φ x y z s t k p) : Typed Ξ p (power 3) := by
  cases a with
  | one a b c =>
    exact .pair (.pair (leSides a.bounds.1.form).2 (leSides b.bounds.1.form).1)
      (leSides c.bounds.1.form).1
  | two a b c =>
    exact .pair (.pair (leSides a.bounds.1.form).2 (leSides b.bounds.1.form).2)
      (leSides c.bounds.1.form).1

def Output.land (a : Output Ξ Φ x y z s t k p) (h : WF Ξ Φ)
    (zy : D Ξ Φ (le z y)) (yx : D Ξ Φ (le y x)) : D Ξ Φ ((simplex 3).atPoint p) := by
  cases a with
  | one a b c => exact (PrismRetract.member (B := base (decls := []) Ξ Φ) h (c.mono b zy)
      (leTrans b.bounds.1 (leTrans yx a.bounds.1))).proof
  | two a b c => exact (PrismRetract.member (B := base (decls := []) Ξ Φ) h
      (leTrans c.bounds.1 (leTrans zy b.bounds.1)) (b.mono a yx)).proof

def Output.agree (a : Output Ξ Φ x y z s t k p) (b_ : Output Ξ Φ x y z s t k q) :
    D Ξ Φ (.eq p q) := by
  cases a with
  | one a b c =>
    cases b_ with
    | one a' b' c' =>
      let h := (leSides a.bounds.1.form).2
      let i := (leSides b.bounds.1.form).1
      exact .pairCongr (.pair h i) (leSides c.bounds.1.form).1 (.pairCongr h i
        (a.eq a' (.refl (leSides a.bounds.1.form).1)) (b.eq b' (.refl (leSides b.bounds.1.form).2)))
        (c.eq c' (.refl (leSides c.bounds.1.form).2))
  | two a b c =>
    cases b_ with
    | two a' b' c' =>
      let h := (leSides a.bounds.1.form).2
      let i := (leSides b.bounds.1.form).2
      exact .pairCongr (.pair h i) (leSides c.bounds.1.form).1 (.pairCongr h i
        (a.eq a' (.refl (leSides a.bounds.1.form).1)) (b.eq b' (.refl (leSides b.bounds.1.form).1)))
        (c.eq c' (.refl (leSides c.bounds.1.form).2))

end RSTT.Simplicial.Segal.Split
