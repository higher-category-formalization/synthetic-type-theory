import ClassifierPilot

/-! A concrete strict family with a noninvertible arrow. -/

namespace TinyInterval.Walking

open Cell Classifier

universe u

abbrev terminal : Space.{0} where
  obj _ := Unit
  res _ := id
  res_id _ := rfl
  res_comp _ _ _ := rfl

def unitMap (X : Space.{u}) : Map X terminal where
  app _ _ := ()
  natural _ _ := rfl

abbrev p := unitMap interval

def accept : Test terminal where
  holds _ _ := True
  restrict {_ _} _ {_} := id

variable {P : Cell} {X : Space.{u}}

theorem reflBelow {n : Nat} (x : Vertex n) : Below x x := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih x.1, id⟩

theorem coord_ext {a b : Coord P} (h : ∀ x, a.val x = b.val x) : a = b := by
  cases a
  cases b
  cases funext h
  rfl

/-- A triangle into the walking arrow is determined by its three vertices,
pointwise in all other parameters. -/
def triangle (l b : Coord P.next) : Coord P.next.next where
  val x := l.val x.1 || ((x.1.2 && x.2) && b.val (x.1.1, x.2))
  mono h := by
    simp only [Bool.or_eq_true, Bool.and_eq_true]
    exact Or.imp (l.mono h.1) (And.imp (And.imp h.1.2 h.2) (b.mono ⟨h.1.1, h.2⟩))

theorem vertical (k : Coord P.next) (x : Vertex P.dim) :
    k.val (x, false) = true → k.val (x, true) = true :=
  k.mono ⟨reflBelow x, fun h => (Bool.false_ne_true h).elim⟩

theorem inner (A : Map X terminal) : Inner p A := by
  intro P σ l b _ _ common
  change Coord P.next at l b
  have match' (x : Vertex P.dim) : l.val (x, true) = b.val (x, false) :=
    congrArg (fun f : Coord P => f.val x) common
  refine ⟨triangle (P := P) l b, ⟨?_, rfl, ?_, ?_⟩, ?_⟩
  · apply coord_ext
    rintro ⟨⟨x, i⟩, j⟩
    cases i <;> cases j <;> rfl
  · apply coord_ext
    intro x
    change (l.val x || ((x.2 && false) && b.val (x.1, false))) = l.val x
    simp
  · apply coord_ext
    rintro ⟨x,j⟩
    change (l.val (x, true) || ((true && j) && b.val (x, j))) = b.val (x, j)
    rw [match']
    cases j
    · simp
    · cases e : b.val (x, false)
      · simp
      · simp [vertical (P := P) b x e]
  · rintro k ⟨fixed, _, low, high⟩
    change Coord P.next.next at k
    have lo (x : Vertex P.dim) (i : Bool) : k.val ((x,i), false) = l.val (x,i) :=
      congrArg (fun f : Coord P.next => f.val (x,i)) low
    have hi (x : Vertex P.dim) (i : Bool) : k.val ((x,true), i) = b.val (x,i) :=
      congrArg (fun f : Coord P.next => f.val (x,i)) high
    have fix (x : Vertex P.dim) : k.val ((x,false), false) = k.val ((x,false), true) :=
      congrArg (fun f : Coord P.next.next => f.val ((x,false), true)) fixed
    apply coord_ext
    rintro ⟨⟨x, i⟩, j⟩
    change k.val ((x,i),j) = (l.val (x,i) || ((i && j) && b.val (x,j)))
    cases i <;> cases j
    · simpa using lo x false
    · simpa using (fix x).symm.trans (lo x false)
    · simpa using lo x true
    · rw [hi, match']
      cases e : b.val (x, false)
      · simp
      · simp [vertical (P := P) b x e]

/-- A local lift over the point is necessarily a constant edge. -/
theorem local_constant (l : Coord P.next) (h : (locally p).holds P l) :
    l = (l.pull (endpoint P false)).pull (drop P) := by
  let b := (l.pull (endpoint P false)).pull (drop P)
  have atP : LocalAt p P l := h P (ident P)
  obtain ⟨t, ⟨_, _, ht, dt⟩, _⟩ := atP b rfl rfl
  change Coord P.next.next at t
  apply coord_ext
  rintro ⟨x,i⟩
  change l.val (x,i) = l.val (x,false)
  cases i
  · rfl
  have lo : t.val ((x,true), false) = l.val (x,true) :=
    congrArg (fun f : Coord P.next => f.val (x,true)) ht
  have diag : t.val ((x,true), true) = l.val (x,false) :=
    congrArg (fun f : Coord P.next => f.val (x,true)) dt
  have rev : l.val (x,true) = true → l.val (x,false) = true := by
    rw [← lo, ← diag]
    exact vertical (P := P.next) t (x,true)
  cases e : l.val (x,true)
  · cases d : l.val (x,false)
    · rfl
    · exact (Bool.false_ne_true (e.symm.trans (vertical (P := P) l x d))).elim
  · exact (rev e).symm

/-- Composing with an identity has a unique factorization. -/
theorem constant_universal (A : Map X terminal) (x : X.obj P.next) (a : Coord P) :
    Universal p A (P := P) x (a.pull (drop P)) := by
  intro Q f σ _ b _ common
  change Coord Q.next at b
  have same (z : Vertex Q.dim) : b.val (z,false) = (a.pull f).val z :=
    congrArg (fun c : Coord Q => c.val z) common
  let t := b.pull (cut Q ≫ initial Q)
  refine ⟨t, ⟨?_, rfl, ?_, ?_⟩, ?_⟩
  · apply coord_ext
    rintro ⟨⟨z,i⟩,j⟩
    change b.val (z,i && (i && j)) = b.val (z,i && j)
    simp
  · apply coord_ext
    rintro ⟨z,i⟩
    change b.val (z,i && false) = (a.pull f).val z
    simp [same]
  · apply coord_ext
    rintro ⟨z,i⟩
    change b.val (z,i && i) = b.val (z,i)
    simp
  · rintro k ⟨fixed, _, low, high⟩
    change Coord Q.next.next at k
    have lo (z : Vertex Q.dim) (i : Bool) : k.val ((z,i), false) = (a.pull f).val z :=
      congrArg (fun c : Coord Q.next => c.val (z,i)) low
    have hi (z : Vertex Q.dim) (i : Bool) : k.val ((z,i),i) = b.val (z,i) :=
      congrArg (fun c : Coord Q.next => c.val (z,i)) high
    have fix (z : Vertex Q.dim) : k.val ((z,false), false) = k.val ((z,false), true) :=
      congrArg (fun c : Coord Q.next.next => c.val ((z,false), true)) fixed
    apply coord_ext
    rintro ⟨⟨z, i⟩, j⟩
    change k.val ((z,i),j) = b.val (z,i && j)
    cases i <;> cases j
    · exact hi z false
    · exact (fix z).symm.trans (hi z false)
    · exact (lo z true).trans (same z).symm
    · exact hi z true

theorem locally_at_source (l : Coord P.next) (a : Coord P)
    (src : interval.res (endpoint P false) l = a) (h : (locally p).holds P l) :
    l = a.pull (drop P) := by
  rw [local_constant l h]
  exact congrArg (fun x : Coord P => x.pull (drop P)) src

theorem geometry (X : Space.{u}) : Geometry p accept X where
  local_unique _ _ _ _ _ a l k hl hl' hk hk' :=
    (locally_at_source l a hl.2 hl').trans (locally_at_source k a hk.2 hk').symm
  promote A _ _ _ P x l _ hl := by
    change Coord P.next at l
    rw [local_constant l hl]
    exact constant_universal A x _

theorem family (A : Map X terminal) : Cocartesian p accept A := by
  refine ⟨fun _ _ => trivial, inner A, ?_⟩
  intro P x a _
  exact ⟨Coord.pull a (drop P), ⟨rfl, rfl⟩, constant_universal A x a⟩

theorem factors (A : Map X terminal) :
    ∃ F : Map X (Cat p accept), (catTest p accept).forget.comp F = A :=
  ((catTest p accept).factor _).mpr ((cat_iff (geometry X) A).mpr (family A))

theorem not_covariant : ¬ Covariant p (unitMap terminal) := by
  intro h
  let P : Cell := ⟨0,0⟩
  let a : Coord P := ⟨fun _ => false, fun _ => id⟩
  have u := h P () a rfl
  have e : a.pull (drop P) = axis P := u.eq ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  exact Bool.false_ne_true (congrArg (fun c : Coord P.next => c.val ((),true)) e)

theorem no_S_code :
    ¬ ∃ F : Map terminal (S p), (acov p).forget.comp F = unitMap terminal :=
  fun h => not_covariant ((factors_S _ _).mp h)

/-- No reverse edge exists. -/
theorem noninvertible (l : Coord (Cell.next ⟨0,0⟩)) (src : l.val ((),true) = false) :
    l.val ((),false) ≠ true :=
  fun h => Bool.false_ne_true (src.symm.trans (vertical (P := ⟨0,0⟩) l () h))

end TinyInterval.Walking
