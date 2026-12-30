import Foundation.RSTT.Ordinary.Derived.Identity.Contraction

/-!
# Both based path spaces are contractible

For p : a = b one induction generates a line from (a,refl a) to
(b,p) in the left-based space, or from (b,refl b) to (a,p) in the
right-based space. In the second motive the base itself varies.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S} {n m l : Nat}
  {B : Base T n} {Γ : Ctx S n m} {Θ : Ctx S n l}
  {A D E : Ty S n m} {P : Ty S n (m+1)} {C : Ty S n (m+2)}
  {a b c d p q f : Tm S n m}

theorem Ty.atPath_two (C : Ty S n (m+2)) (b p : Tm S n m) :
    C.atPath b p = C.sub (TSub.two b p) := by
  rw [atPath, sub_comp, TSub.lift_one_arg]
  rfl

theorem Ty.drop_two (A : Ty S n m) (a b : Tm S n m) :
    (A.sub TSub.dropTwo).sub (TSub.two a b) = A := by
  rw [sub_comp]
  exact A.sub_id

theorem Tm.drop_two (x a b : Tm S n m) :
    (x.sub TSub.dropTwo).sub (TSub.two a b) = x := by
  rw [sub_comp]
  exact x.sub_id

theorem Ty.toPoint_sub (A : Ty S n m) (a : Tm S n m) (σ : TSub S n m l) :
    (A.toPoint a).sub (TSub.lift σ) = (A.sub σ).toPoint (a.sub σ) := by
  rw [toPoint, sub, Ty.shift_sub, Tm.shift_sub]
  rfl

/-- Type an arbitrary motive at the generic endpoint and generic path. -/
def Derivation.genericPath (x : HasType B Γ a A) :
    HasType B ((Γ.snoc A).snoc (A.fromPoint a)) (.var 0)
      (.path (A.sub TSub.dropTwo) (a.sub TSub.dropTwo) (.var 1)) := by
  have p := x.fromPoint.newest
  rw [Ty.fromPoint, Ty.sub, Ty.sub_comp, Tm.sub_comp] at p
  exact p

/-- Induction returning an inhabitant. The term still contains the full motive. -/
def Witness.inductPath (M : IsType B ((Γ.snoc A).snoc (A.fromPoint a)) C)
    (u : Witness B Γ (C.sub (TSub.two a (.refl a)))) (e : HasType B Γ p (.path A a b)) :
    Witness B Γ (C.sub (TSub.two b p)) := by
  rw [← Ty.atPath_two]
  refine ⟨.inductPath A a C u.term b p, M.inductPath ?_ e⟩
  rw [Ty.atPath_two]
  exact u.typed

/-- Contract a Σ-type using a line to the pair of generic fields. -/
def contractPair (x : HasType B Γ d (.sigma A P))
    (k : Path B ((Γ.snoc A).snoc P) ((Ty.sigma A P).sub TSub.dropTwo)
      (d.sub TSub.dropTwo) (.pair (.var 1) (.var 0))) :
    Contr B Γ (.sigma A P) := by
  refine contract x ⟨_, x.fromPoint.splitBody (d := k.term) ?_⟩
  rw [Ty.fromPoint, Ty.sub, Ty.sub_comp, Tm.sub_comp]
  exact k.typed

inductive PathEnd where
  | left
  | right

namespace PathEnd

def family (side : PathEnd) (A : Ty S n m) (a : Tm S n m) : Ty S n (m+1) :=
  match side with
  | .left => A.fromPoint a
  | .right => A.toPoint a

def space (side : PathEnd) (A : Ty S n m) (a : Tm S n m) : Ty S n m :=
  .sigma A (side.family A a)

def line (side : PathEnd) (A : Ty S n m) (a b p : Tm S n m) : Ty S n m :=
  match side with
  | .left => .path (left.space A a) (.pair a (.refl a)) (.pair b p)
  | .right => .path (right.space A b) (.pair b (.refl b)) (.pair a p)

theorem space_sub (s : PathEnd) (A : Ty S n m) (a : Tm S n m) (σ : TSub S n m l) :
    (s.space A a).sub σ = s.space (A.sub σ) (a.sub σ) := by
  cases s <;> simp only [space, family, Ty.sub, Ty.fromPoint_sub, Ty.toPoint_sub]

theorem line_sub (s : PathEnd) (A : Ty S n m) (a b p : Tm S n m) (σ : TSub S n m l) :
    (s.line A a b p).sub σ = s.line (A.sub σ) (a.sub σ) (b.sub σ) (p.sub σ) := by
  cases s <;> simp only [line, Ty.sub, Tm.sub, space_sub]

def center (s : PathEnd) (x : HasType B Γ a A) : HasType B Γ (.pair a (.refl a)) (s.space A a) := by
  cases s
  · exact .pair x.regular.out x.fromPoint x (by rw [family, Ty.fromPoint_inst]; exact .introId x)
  · exact .pair x.regular.out x.toPoint x (by rw [family, Ty.toPoint_inst]; exact .introId x)

def lineForm (s : PathEnd) (e : HasType B Γ p (.path A a b)) : IsType B Γ (s.line A a b p) := by
  let h := e.regular.out.openPath
  let x := h.2.1
  let y := h.2.2
  cases s
  · let u := left.center x
    exact .pathF u.regular.out u (.pair h.1 x.fromPoint y (by rw [family, Ty.fromPoint_inst]; exact e))
  · let u := right.center y
    exact .pathF u.regular.out u (.pair h.1 y.toPoint x (by rw [family, Ty.toPoint_inst]; exact e))

def linePath (s : PathEnd) (e : HasType B Γ p (.path A a b)) : Witness B Γ (s.line A a b p) := by
  let x := e.regular.out.openPath.2.1
  have u := s.lineForm x.genericPath
  have r : Witness B Γ (s.line A a a (.refl a)) := by
    cases s
    · exact (Derivation.introId (left.center x)).witness
    · exact (Derivation.introId (right.center x)).witness
  have d := Witness.inductPath u (by
    rw [line_sub, Ty.drop_two, Tm.drop_two]
    exact r) e
  rw [line_sub, Ty.drop_two, Tm.drop_two] at d
  exact d

def contractible (s : PathEnd) (x : HasType B Γ a A) : Contr B Γ (s.space A a) := by
  refine contractPair (s.center x) ?_
  change Path _ _ ((s.space A a).sub TSub.dropTwo) _ _
  rw [space_sub, Tm.sub, Tm.sub]
  cases s
  · exact left.linePath x.genericPath
  · have t := x.toPoint.newest
    rw [Ty.toPoint, Ty.sub, Ty.sub_comp, Tm.sub_comp] at t
    exact right.linePath t

end PathEnd

end RSTT.Ordinary
