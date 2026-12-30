import FamilyTransfer.Lifts.Cone

/-!
# Squares with a constant side

Given two consecutive arrows, fold the spare triangle of the square onto
the diagonal. For a strict Segal object this is the unique square with
the prescribed three sides. The ordinals in the two coordinates are
written (t,s), with s the parameter of the based arrow.
-/
namespace RSTT.Simplicial.Families.Covariant
open Transfer Transfer.Double Transfer.Geometric

universe a e w r
variable {A : Double.{a}} {E : Double.{e}} {W : Double.{w}} {V : Double.{r}}
  {p : Hom E A} {x y : Hom W A} {f : Directed x y} {u : Sec p x} {v : Sec p y}

namespace Box

abbrev Box (W A : Double) := Hom (prod (prod W intervalObject) intervalObject) A

variable {z : Hom W A} (f : Directed x y) (g : Directed y z) (r : Inverse (rs55 A))

def corner (i j : Fin 2) : Fin 3 := if j = 0 then 0 else if i = 0 then 1 else 2

def fold {m : Nat} (a b : Arrow m 1) : Arrow m 2 where
  fn i := corner (a i) (b i)
  mono h := (show ∀ i j k l : Fin 2, i ≤ k → j ≤ l → corner i j ≤ corner k l by decide)
    _ _ _ _ (a.mono h) (b.mono h)

def foldMap (W : Double) :
    Hom (prod (prod W intervalObject) intervalObject) (prod W (simplexAt 2)) where
  app z := (z.1.1, fold z.1.2 z.2)
  nat _ _ _ := rfl

def extend : Box W A := (Vertical.triangle f g r).comp (foldMap W)

theorem initial : (extend f g r).comp (over (pinAt W 0) intervalObject) = f.run := by
  refine Eq.trans ?_ (Vertical.left f g r)
  apply Hom.ext
  intro m n z
  apply congrArg (Vertical.triangle f g r).app
  refine Prod.ext rfl (Arrow.ext ?_)
  exact fun i => (show ∀ j : Fin 2, corner 0 j = e01 j by decide) ((show Arrow m 1 from z.2) i)

theorem bottom : (extend f g r).comp (pinAt _ 0) = x.comp (fst _ _) := by
  have h := congrArg (fun q => Hom.comp q ((pinAt W 0).comp (fst W intervalObject)))
    (initial f g r)
  exact h.trans (congrArg (fun q => Hom.comp q (fst _ _)) f.src)

theorem top : (extend f g r).comp (pinAt _ 1) = g.run := by
  refine Eq.trans ?_ (Vertical.right f g r)
  apply Hom.ext
  intro m n z
  apply congrArg (Vertical.triangle f g r).app
  refine Prod.ext rfl (Arrow.ext ?_)
  exact fun i => (show ∀ t : Fin 2, corner t 1 = e12 t by decide) ((show Arrow m 1 from z.2) i)

theorem final : (extend f g r).comp (over (pinAt W 1) intervalObject) =
    (Vertical.compose f g r).run := by
  apply Hom.ext
  intro m n z
  apply congrArg (Vertical.triangle f g r).app
  refine Prod.ext rfl (Arrow.ext ?_)
  exact fun i => (show ∀ j : Fin 2, corner 1 j = e02 j by decide) ((show Arrow m 1 from z.2) i)

/-- The cuts of any two interval simplices are comparable. -/
private theorem cover {m : Nat} (a b : Arrow m 1) :
    (late.comp (fold a b) = a ∧ early.comp (fold a b) = b) ∨
    (early.comp (fold b a) = a ∧ late.comp (fold b a) = b) := by
  have ordered (a b : Arrow m 1) (p : Interval.length a ≤ Interval.length b) :
      late.comp (fold a b) = a ∧ early.comp (fold a b) = b := by
    have h := Interval.step_order.mp p
    rw [Interval.step_length, Interval.step_length] at h
    exact ⟨Arrow.ext fun i =>
      (show ∀ j k : Fin 2, j ≤ k → late (corner j k) = j by decide) _ _ (h i),
      Arrow.ext fun i =>
      (show ∀ j k : Fin 2, j ≤ k → early (corner j k) = k by decide) _ _ (h i)⟩
  rcases Fin.le_total (Interval.length a) (Interval.length b) with h|h
  · exact .inl (ordered a b h)
  · exact .inr (And.symm (ordered b a h))

theorem ext {l k : Box W A} (h : l.comp (Gray.wedge W late early) = k.comp (Gray.wedge W late early))
    (e : l.comp (Gray.wedge W early late) = k.comp (Gray.wedge W early late)) : l = k := by
  apply Hom.ext
  rintro m n ⟨⟨w,a⟩,b⟩
  rcases cover a b with ⟨p,q⟩|⟨p,q⟩
  · have t := Hom.at h (w,fold a b)
    change l.app ((w,late.comp (fold a b)),early.comp (fold a b)) =
      k.app ((w,late.comp (fold a b)),early.comp (fold a b)) at t
    rw [p,q] at t
    exact t
  · have t := Hom.at e (w,fold b a)
    change l.app ((w,early.comp (fold b a)),late.comp (fold b a)) =
      k.app ((w,early.comp (fold b a)),late.comp (fold b a)) at t
    rw [p,q] at t
    exact t

def first (l : Box W A) := l.comp (Gray.wedge W late early)
def second (l : Box W A) := l.comp (Gray.wedge W early late)

private theorem side (l : Box W A) {a b : Arrow 2 1} {c d : Arrow 1 1} (p : Arrow 1 2)
    (h : a.comp p = c) (k : b.comp p = d) :
    (l.comp (Gray.wedge W a b)).comp (edgeFace W p) = l.comp (Gray.leg W c d) := by
  subst c d
  rfl

theorem first_eq (l : Box W A) (a : l.comp (over (pinAt W 0) intervalObject) = f.run)
    (b : l.comp (pinAt _ 1) = g.run) :
    first l = Vertical.triangle f g r := by
  apply Vertical.unique
  · exact (side l (a := late) (b := early) (c := constAt 0) (d := .id 1)
      e01 (Arrow.pair_ext rfl rfl) (Arrow.pair_ext rfl rfl)).trans a
  · exact (side l (a := late) (b := early) (c := .id 1) (d := constAt 1)
      e12 (Arrow.pair_ext rfl rfl) (Arrow.pair_ext rfl rfl)).trans b

include r in
theorem second_eq (l : Box W A) (a : l.comp (pinAt _ 0) = x.comp (fst _ _)) :
    second l = (l.comp (over (pinAt W 1) intervalObject)).comp (base W
      (horizontal (⟨fun t => late.comp t, fun _ _ => rfl⟩ : Map (standard 2) (standard 1)))) := by
  let g := l.comp (over (pinAt W 1) intervalObject)
  have e : g.comp (pinAt W 0) = x := congrArg (fun k => Hom.comp k (pinAt W 1)) a
  let d : Directed x (g.comp (pinAt W 1)) := ⟨g,e,rfl⟩
  refine Eq.trans ?_ (Vertical.unique (Directed.refl x) d r _ ?_ ?_).symm
  · apply Vertical.unique
    · exact (side l (a := early) (b := late) (c := .id 1) (d := constAt 0)
        e01 (Arrow.pair_ext rfl rfl) (Arrow.pair_ext rfl rfl)).trans a
    · exact side l e12 (Arrow.pair_ext rfl rfl : early.comp e12 = constAt 1)
        (Arrow.pair_ext rfl rfl : late.comp e12 = .id 1)
  · refine Eq.trans ?_ (congrArg (fun k => Hom.comp k (fst W intervalObject)) e)
    apply Hom.ext
    intro m n z
    exact congrArg g.app (Prod.ext rfl (congrArg
      (fun a : Arrow 1 1 => a.comp z.2) (show late.comp e01 = constAt 0 from Arrow.pair_ext rfl rfl)))
  · apply Hom.ext
    intro m n z
    exact congrArg g.app (Prod.ext rfl (congrArg
      (fun a : Arrow 1 1 => a.comp z.2) (show late.comp e12 = .id 1 from Arrow.pair_ext rfl rfl)))

include r in
theorem fixed (l : Box W A) (a : l.comp (pinAt _ 0) = x.comp (fst _ _)) :
    (first l).comp (edgeFace W e02) = l.comp (over (pinAt W 1) intervalObject) := by
  have e : (first l).comp (edgeFace W e02) = (second l).comp (edgeFace W e02) :=
    (side l e02 (Arrow.pair_ext rfl rfl : late.comp e02 = .id 1)
      (Arrow.pair_ext rfl rfl : early.comp e02 = .id 1)).trans
    (side l e02 (Arrow.pair_ext rfl rfl : early.comp e02 = .id 1)
      (Arrow.pair_ext rfl rfl : late.comp e02 = .id 1)).symm
  rw [e, second_eq r l a]
  apply Hom.ext
  intro m n z
  exact congrArg (l.comp (over (pinAt W 1) intervalObject)).app (Prod.ext rfl (congrArg
    (fun a : Arrow 1 1 => a.comp z.2) (show late.comp e02 = .id 1 from Arrow.pair_ext rfl rfl)))

theorem unique (l : Box W A)
    (a : l.comp (over (pinAt W 0) intervalObject) = f.run)
    (b : l.comp (pinAt _ 1) = g.run)
    (c : l.comp (pinAt _ 0) = x.comp (fst _ _)) : l = extend f g r := by
  have e := (first_eq f g r l a b).trans
    (first_eq f g r _ (initial f g r) (top f g r)).symm
  refine ext e ?_
  change second l = second (extend f g r)
  rw [second_eq r l c, second_eq r _ (bottom f g r), ← fixed r l c,
    ← fixed r _ (bottom f g r), e]

end Box
end RSTT.Simplicial.Families.Covariant
