import ModalSpaces.Codes
import ModalSpaces.Syntax

/-!
# A context action for opposite domains

Precompose the horizontal simplicial action with ordinal reversal. The
opposite of any space display admits uniform lifts from the last endpoint.
Classify the opposite of the generic display once to obtain a stable
coding operation on space terms under the opposite lock.
-/
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Modal.Opposite
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension Transfer.Geometric Families.Covariant
universe u v w
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 160000

variable {k m n : Nat}

def rev (a : Transfer.Arrow k m) : Transfer.Arrow k m :=
  ⟨fun i => (a i.rev).rev,fun h => Fin.rev_le_rev.mpr (a.mono (Fin.rev_le_rev.mpr h))⟩

theorem rev_id (k : Nat) : rev (.id k) = .id k :=
  Transfer.Arrow.ext fun _ => Fin.rev_rev _

theorem rev_comp (a : Transfer.Arrow m n) (b : Transfer.Arrow k m) :
    (rev a).comp (rev b) = rev (a.comp b) := by
  apply Transfer.Arrow.ext
  intro i
  change (a (b i.rev).rev.rev).rev = _
  rw [Fin.rev_rev]
  rfl

theorem twice (a : Transfer.Arrow k m) : rev (rev a) = a := by
  apply Transfer.Arrow.ext
  intro i
  change (a i.rev.rev).rev.rev = a i
  rw [Fin.rev_rev, Fin.rev_rev]

def op (X : Double.{u}) : Double.{u} where
  level := X.level
  pull a b := X.pull (rev a) b
  id z := by rw [rev_id, X.id]
  comp i j a b z := by rw [X.comp, rev_comp]

variable {X : Double.{v}} {Y : Double.{w}} {E B : Double.{u}} {p : Hom E B}

def flip (g : Hom X Y) : Hom (op X) (op Y) :=
  ⟨g.app, fun i j => g.nat (rev i) j⟩

def turn (t : Hom (op X) Y) : Hom X (op Y) where
  app := t.app
  nat i j z := by
    have h := t.nat (rev i) j z
    change t.app (X.pull (rev (rev i)) j z) = _ at h
    rw [twice] at h
    exact h

def unturn (t : Hom X (op Y)) : Hom (op X) Y where
  app := t.app
  nat i j z := by
    have h := t.nat (rev i) j z
    change _ = Y.pull (rev (rev i)) j (t.app z) at h
    rw [twice] at h
    exact h

theorem turn_unturn (g : Hom X (op Y)) : turn (unturn g) = g := rfl

theorem unturn_turn (g : Hom (op X) Y) : unturn (turn g) = g := rfl

theorem flip_id (X : Double.{v}) : flip (.id X) = .id (op X) := rfl

theorem flip_comp (f : Hom X Y) (g : Hom Y B) :
    flip (g.comp f) = (flip g).comp (flip f) := rfl

theorem lifts {i : Hom X Y} (h : Lifts (flip i) p) : Lifts i (flip p) := by
  intro l r e
  obtain ⟨f,a,b⟩ := h (unturn l) (unturn r) (Hom.ext fun z => Hom.at e z)
  exact ⟨turn f,Hom.ext fun z => Hom.at a z,Hom.ext fun z => Hom.at b z⟩

private def rect (m n : Nat) : Double.Equiv (op (rectangle m n)) (rectangle m n) where
  hom := ⟨fun z => (rev z.1,z.2),fun i _ z => Prod.ext
    ((rev_comp z.1 (rev i)).symm.trans (congrArg (rev z.1).comp (twice i))) rfl⟩
  inv := ⟨fun z => (rev z.1,z.2),fun i _ z => Prod.ext (rev_comp z.1 i).symm rfl⟩
  left z := Prod.ext (twice z.1) rfl
  right z := Prod.ext (twice z.1) rfl

private theorem missing {a : Transfer.Arrow k m} (h : misses a) : misses (rev a) := by
  obtain ⟨j,hj⟩ := h
  exact ⟨j.rev,fun i h => hj i.rev (Fin.rev_inj.mp h)⟩

private def wall (m n : Nat) (j : Fin (n+2)) :
    Double.Equiv (op (hornWall m n j)) (hornWall m n j) where
  hom := ⟨fun z => ⟨(rev z.val.1,z.val.2),z.property.imp_left missing⟩,
    fun i b z => Subtype.ext ((rect m (n+1)).hom.nat i b z.val)⟩
  inv := ⟨fun z => ⟨(rev z.val.1,z.val.2),z.property.imp_left missing⟩,
    fun i b z => Subtype.ext ((rect m (n+1)).inv.nat i b z.val)⟩
  left z := Subtype.ext ((rect m (n+1)).left z.val)
  right z := Subtype.ext ((rect m (n+1)).right z.val)

def horn (m n : Nat) (j : Fin (n+2)) :
    Comparison (flip (hornMap m n j)) (hornMap m n j) :=
  ⟨wall m n j,rect m (n+1),fun _ => rfl⟩

theorem fib (hp : Fib p) : Fib (flip p) :=
  (hornTest _).mp fun m n j => lifts
    (changeSource (horn m n j).symm _ ((hornTest _).mpr hp m n j))

def interval (X : Double.{u}) :
    Double.Equiv (op (prod X intervalObject)) (prod (op X) intervalObject) where
  hom := ⟨fun z => (z.1,rev z.2),fun i _ z => Prod.ext rfl
    ((rev_comp z.2 (rev i)).symm.trans (congrArg (rev z.2).comp (twice i)))⟩
  inv := ⟨fun z => (z.1,rev z.2),fun i _ z => Prod.ext rfl (rev_comp z.2 i).symm⟩
  left z := Prod.ext rfl (twice z.2)
  right z := Prod.ext rfl (twice z.2)

def endpoints (X : Double.{u}) : Comparison (flip (pinAt X 1)) (pinAt (op X) 0) :=
  ⟨⟨.id _,.id _, fun _ => rfl,fun _ => rfl⟩,interval X,
    fun _ => Prod.ext rfl (Transfer.Arrow.ext fun _ => rfl)⟩

theorem backward (hp : IsReedyLeftFibration (map p)) : Backward (flip p) := by
  obtain ⟨s⟩ := Transport.forward hp
  intro W
  apply lifts
  apply changeSource (endpoints W).symm
  intro l r e
  let a := Sec.extend (p := p) (a := atEnd B 0)
    (curry r) ⟨l,e.trans (at_curry r 0).symm⟩
  have h : (a29 p).comp (s.lift.comp a) = a :=
    congrArg (fun z => Hom.comp z a) s.along
  exact ⟨uncurry (s.lift.comp a),congrArg (Sec.var p (atEnd B 0)).map.comp h,
    (congrArg uncurry (congrArg (Sec.drop p (atEnd B 0)).comp h)).trans
      (uncurry_curry r)⟩

def present (P : Presentation.{v} p) : Presentation.{v} (flip p) where
  Slot := P.Slot
  read := P.read
  over := P.over
  write := P.write
  read_write := P.read_write
  inj := P.inj

def classifier : Classification (flip pointed.{u}) Codes.d :=
  Codes.classify (present tests.smallFamily) (fib generic_left.1)

variable {Γ Δ : Double.{u+1}}

def lock (a : Hom (op Γ) Spaces.{u}) : Codes.Code Γ :=
  classifier.name.comp (turn a)

theorem lock_pull (a : Hom (op Γ) Spaces.{u}) (g : Hom Δ Γ) :
    lock (a.comp (flip g)) = (lock a).comp g := rfl

section Terms
variable {a : Hom (op Γ) Spaces.{u}}

def locked (x : Sec pointed a) : Sec (flip pointed) (turn a) :=
  ⟨turn x.map,Hom.ext fun z => Hom.at x.lies z⟩

def unlocked (x : Sec (flip pointed) (turn a)) : Sec pointed a :=
  ⟨unturn x.map,Hom.ext fun z => Hom.at x.lies z⟩

def introTerm (x : Sec pointed a) : Codes.Term (lock a) :=
  classifier.encode (locked x)

def readTerm (x : Codes.Term (lock a)) : Sec pointed a :=
  unlocked (classifier.decode (a := turn a) x)

theorem beta (x : Sec pointed a) : readTerm (introTerm x) = x :=
  congrArg (unlocked (a := a)) (classifier.beta (locked x))

theorem eta (x : Codes.Term (lock a)) : introTerm (readTerm x) = x :=
  classifier.eta (a := turn a) x

theorem intro_pull (x : Sec pointed a) (g : Hom Δ Γ) :
    introTerm (x.pull (flip g)) = (introTerm x).pull g := rfl

theorem read_pull (x : Codes.Term (lock a)) (g : Hom Δ Γ) :
    readTerm (a := a.comp (flip g)) (x.pull g) = (readTerm x).pull (flip g) := rfl

end Terms

theorem against (a : Hom (op Γ) Spaces.{u}) : CodesPi.Against (lock a) := by
  let F := classifier.{u}
  let i := turn a
  let e : Comparison (Sec.drop (flip pointed) i) (CodesPi.display (lock a)) :=
    ⟨⟨Codes.Change.pack F i, Codes.Change.unpack F i,
      fun z => Hom.at (Codes.Change.unpack_pack F i) z,
      fun z => Hom.at (Codes.Change.pack_unpack F i) z⟩,
     ⟨.id _,.id _,fun _ => rfl,fun _ => rfl⟩,fun _ => rfl⟩
  exact fun Z => (e.lifts _).mp ((backward generic_left).pull i Z)

def pi (a : Hom (op Γ) Spaces.{u}) (b : CodesPi.Space (Codes.Extend (lock a))) :
    CodesPi.Space Γ :=
  CodesPi.pi (against a) b

theorem pi_pull (a : Hom (op Γ) Spaces.{u}) (b : CodesPi.Space (Codes.Extend (lock a)))
    (g : Hom Δ Γ) :
    pi (a.comp (flip g)) (b.comp (lift Codes.d (lock a) g)) = (pi a b).comp g :=
  CodesPi.pi_pull (against a) b g

/-- A space variable in the opposite context can serve as an ordinary
index in this context. Its code is stable under substitution into the
edge calculus as well as change of the ambient context. -/
def index {I : Type v} {P : DU.Scope.{v,w} I} (ρ : DU.Env P (op Γ)) (i : I) :
    Codes.Code Γ := lock (ρ.code i)

theorem index_pull {I : Type v} {P : DU.Scope.{v,w} I}
    (ρ : DU.Env P (op Γ)) (i : I) (g : Hom Δ Γ) :
    index (ρ.pull (flip g)) i = (index ρ i).comp g := rfl

theorem index_subst {I : Type v} {P Q : DU.Scope.{v,w} I}
    (ρ : DU.Env P (op Γ)) (i : I) (σ : DU.Subst Q P) :
    index (ρ.replace σ) i = index ρ i := rfl

end
end RSTT.Simplicial.DirectedUniverse.Modal.Opposite
