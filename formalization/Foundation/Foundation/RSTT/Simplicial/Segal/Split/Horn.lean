import Foundation.RSTT.Simplicial.Segal.Split.Six

/-!
# Membership on the union X in the proof of RS 5.21

The two outer faces are shared. The retained inner face is stable
because the same comparison is used twice on its incident coordinates.
-/
namespace RSTT.Simplicial.Segal.Split
open RSTT RSTT.Ordinary RSTT.Simplicial
open RSTT.Simplicial.PrismRetract (triple)

variable {n m : Nat} {Ξ : CubeCtx sig n} {Φ Ψ Ω : TopeCtx sig n}
  {Γ : Ctx sig n m} {A : Ty sig n m} {a b f : Tm sig n m}
  {p q x y z s t u v w : Point sig n}

variable {k : Side}

def splitOr {r l o : Tope sig n} (d : D Ξ Φ (.disj r l))
    (left : D Ξ (r :: Φ) r → D Ξ (r :: Φ) o) (right : D Ξ (l :: Φ) l → D Ξ (l :: Φ) o) :
    D Ξ Φ o :=
  .casesOr d (left (.hyp .here d.form.disj_sides.1)) (right (.hyp .here d.form.disj_sides.2))

def Output.wk (a : Output Ξ Φ x y z s t k p) (r : Tope sig n) :
    Output Ξ (r :: Φ) x y z s t k p := by
  cases a with
  | one a b c => exact .one (a.wk _) (b.wk _) (c.wk _)
  | two a b c => exact .two (a.wk _) (b.wk _) (c.wk _)

def Output.bounds (a : Output Ξ Φ x y z s t k p) :
    (D Ξ Φ (le x p.fst.fst) × D Ξ Φ (le s p.fst.fst)) ×
    (D Ξ Φ (le p.snd z) × D Ξ Φ (le p.snd t)) := by
  cases a with
  | one a b c =>
    let e := PrismRetract.coordinates (B := base (decls := []) Ξ Φ) (leSides a.bounds.1.form).2
      (leSides b.bounds.1.form).1 (leSides c.bounds.1.form).1
    exact ⟨⟨.relCongrRight () e.first.symm a.bounds.1, .relCongrRight () e.first.symm a.bounds.2⟩,
      .relCongrLeft () e.third.symm c.bounds.1, .relCongrLeft () e.third.symm c.bounds.2⟩
  | two a b c =>
    let e := PrismRetract.coordinates (B := base (decls := []) Ξ Φ) (leSides a.bounds.1.form).2
      (leSides b.bounds.1.form).2 (leSides c.bounds.1.form).1
    exact ⟨⟨.relCongrRight () e.first.symm a.bounds.1, .relCongrRight () e.first.symm a.bounds.2⟩,
      .relCongrLeft () e.third.symm c.bounds.1, .relCongrLeft () e.third.symm c.bounds.2⟩

def topFace (k : Side) (hp : Typed Ξ p (power 3)) (a : D Ξ Φ ((simplex 3).atPoint p))
    (h : D Ξ Φ (le one p.fst.fst)) : D Ξ Φ (k.rim.atPoint p) :=
  (faceInHorn 3 k.index 0 (by cases k <;> decide)).apply hp
    (.conj a (leAntisymm (upper hp.fst.fst) h))

def bottomFace (k : Side) (hp : Typed Ξ p (power 3)) (a : D Ξ Φ ((simplex 3).atPoint p))
    (h : D Ξ Φ (le p.snd zero)) : D Ξ Φ (k.rim.atPoint p) :=
  (faceInHorn 3 k.index 3 (by cases k <;> decide)).apply hp
    (.conj a (leAntisymm (lower hp.snd) h))

def innerOne (a : Output Ξ Φ x y z s t .omit1 p) (d : D Ξ Φ ((simplex 3).atPoint p))
    (h : D Ξ Φ (.eq z y)) : D Ξ Φ (Side.omit1.rim.atPoint p) := by
  have hp := a.typed
  cases a with
  | one a b c =>
    let e := PrismRetract.coordinates (B := base (decls := []) Ξ Φ) (leSides a.bounds.1.form).2
      (leSides b.bounds.1.form).1 (leSides c.bounds.1.form).1
    exact (faceInHorn 3 1 2 (by decide)).apply hp
      (.conj d (.trans e.third (.trans (c.eq b h) e.second.symm)))

def innerTwo (a : Output Ξ Φ x y z s t .omit2 p) (d : D Ξ Φ ((simplex 3).atPoint p))
    (h : D Ξ Φ (.eq y x)) : D Ξ Φ (Side.omit2.rim.atPoint p) := by
  have hp := a.typed
  cases a with
  | two a b c =>
    let e := PrismRetract.coordinates (B := base (decls := []) Ξ Φ) (leSides a.bounds.1.form).2
      (leSides b.bounds.1.form).2 (leSides c.bounds.1.form).1
    exact (faceInHorn 3 2 1 (by decide)).apply hp
      (.conj d (.trans e.second (.trans (b.eq a h) e.first.symm)))

def rimLeft (hq : Typed Ξ q (power 3)) (a : Output Ξ Φ q.fst.fst q.fst.snd q.snd s t k p)
    (d : D Ξ Φ ((simplex 3).atPoint p)) (h : D Ξ Φ (k.rim.atPoint q)) :
    D Ξ Φ (k.rim.atPoint p) := by
  cases k with
  | omit1 =>
    apply splitOr (Tetrahedron.secondSame.forward.apply hq h)
    · intro e
      exact bottomFace _ a.typed (d.weaken _) (.relCongrRight () e.left.symm (a.bounds.2.1.weaken _))
    · intro f
      apply splitOr f
      · intro e
        exact innerOne ((a.wk _).wk _) ((d.weaken _).weaken _) e.left
      · intro e
        exact topFace _ a.typed ((d.weaken _).weaken _)
          (.relCongrLeft () e.right ((a.bounds.1.1.weaken _).weaken _))
  | omit2 =>
    apply splitOr (Tetrahedron.firstSame.forward.apply hq h)
    · intro e
      exact bottomFace _ a.typed (d.weaken _) (.relCongrRight () e.left.symm (a.bounds.2.1.weaken _))
    · intro f
      apply splitOr f
      · intro e
        exact innerTwo ((a.wk _).wk _) ((d.weaken _).weaken _) e.right
      · intro e
        exact topFace _ a.typed ((d.weaken _).weaken _)
          (.relCongrLeft () e.right ((a.bounds.1.1.weaken _).weaken _))

def rimRight (a : Output Ξ Φ x y z q.fst q.snd k p) (d : D Ξ Φ ((simplex 3).atPoint p))
    (h : D Ξ Φ (horn₂₁.atPoint q)) : D Ξ Φ (k.rim.atPoint p) :=
  splitOr h (fun e => topFace k a.typed (d.weaken _) (.relCongrLeft () e (a.bounds.1.2.weaken _)))
    (fun e => bottomFace k a.typed (d.weaken _) (.relCongrRight () e (a.bounds.2.2.weaken _)))

abbrev box := (simplex 3).product (simplex 2)

def Side.inc (k : Side) : Shape.Inclusion theory k.domain box :=
  .fromUnion ((hornInSimplex 3 k.index).product (.refl _))
    ((Shape.Inclusion.refl _).product horn₂₁InSimplex)

def rim (hq : Typed Ξ q (.prod (power 3) (power 2)))
    (a : Output Ξ Φ q.fst.fst.fst q.fst.fst.snd q.fst.snd q.snd.fst q.snd.snd k p)
    (d : D Ξ Φ ((simplex 3).atPoint p)) (h : D Ξ Φ (k.domain.atPoint q)) :
    D Ξ Φ (k.rim.atPoint p) := by
  change D Ξ Φ (.disj ((k.rim.product (simplex 2)).atPoint q)
    (((simplex 3).product horn₂₁).atPoint q)) at h
  rw [ProductOrder.productAt, ProductOrder.productAt] at h
  exact splitOr h (fun e => rimLeft hq.fst (a.wk _) (d.weaken _) e.left)
    (fun e => rimRight (a.wk _) (d.weaken _) e.right)

end RSTT.Simplicial.Segal.Split
