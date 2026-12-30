/-!
# Strict reindexing of named extension displays in sets

For fixed `j : K → L` and `d : E → V`, classify the Leibniz exponential
once. The single generic pullback square below suffices for all context
maps. We also construct an unconditional local choice of that square.
See `../README.md` for the relation to RS v5, Figure 4 and Definition A.10.
-/

namespace Semantics.Coherence

universe k l e v x u g t s

variable {K : Type k} {L : Type l} {E : Type e} {V : Type v}
  {X : Type x} {U : Type u} {G : Type g} {T : Type t} {S : Type s}

/-- The pullback of restriction along `j` and postcomposition by `d`.
An input over a context `G` is a function `G → Parameter j d`. -/
structure Parameter (j : K → L) (d : E → V) where
  family : L → V
  face : K → E
  typed : ∀ a, d (face a) = family (j a)

/-- The generic display. Its fibers impose typing and the prescribed boundary. -/
def project (j : K → L) (d : E → V) (b : L → E) : Parameter j d :=
  ⟨d ∘ b, b ∘ j, fun _ => rfl⟩

variable {j : K → L} {d : E → V} {q : X → U}

theorem project_eq_iff (b : L → E) (p : Parameter j d) :
    project j d b = p ↔ (∀ y, d (b y) = p.family y) ∧ (∀ a, b (j a) = p.face a) := by
  constructor
  · rintro rfl
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  · rintro ⟨ht, ha⟩
    cases p
    exact Parameter.mk.injEq .. |>.mpr ⟨funext ht, funext ha⟩

/-- A full section over `G × L`, with both conditions in the input coordinates. -/
def Body (h : G → Parameter j d) :=
  { b : G → L → E // ∀ γ, project j d (b γ) = h γ }

def Body.pull {h : G → Parameter j d} (b : Body h) (u : T → G) : Body (h ∘ u) :=
  ⟨b.val ∘ u, fun θ => b.property (u θ)⟩

/-- A single pullback square from `project j d` to a display `q`.
The last four fields give a filler of each compatible pair and joint
injectivity of the projections. No reindexing laws are input. -/
structure Classifier (j : K → L) (d : E → V) (q : X → U) where
  code : Parameter j d → U
  top : (L → E) → X
  comm : ∀ b, q (top b) = code (project j d b)
  fill : ∀ p y, q y = code p → L → E
  base : ∀ p y r, project j d (fill p y r) = p
  over : ∀ p y r, top (fill p y r) = y
  unique : ∀ b b', project j d b = project j d b' → top b = top b' → b = b'

namespace Classifier

/-- Taking the generic display itself needs no closure assumption on a universe. -/
def canonical (j : K → L) (d : E → V) : Classifier j d (project j d) where
  code := id
  top := id
  comm _ := rfl
  fill _ b _ := b
  base _ _ r := r
  over _ _ _ := rfl
  unique _ _ _ e := e

variable (C : Classifier j d q) (h : G → Parameter j d)

def name : G → U := C.code ∘ h

theorem name_pull (u : T → G) : C.name (h ∘ u) = C.name h ∘ u := rfl

/-- Terms are lifts of the chosen name through the chosen display. -/
def Term := { f : G → X // ∀ γ, q (f γ) = C.name h γ }

def pull (u : T → G) (f : C.Term h) : C.Term (h ∘ u) :=
  ⟨f.val ∘ u, fun θ => f.property (u θ)⟩

theorem pull_id (f : C.Term h) : C.pull h id f = f := rfl

theorem pull_comp (u : T → G) (v : S → T) (f : C.Term h) :
    C.pull (h ∘ u) v (C.pull h u f) = C.pull h (u ∘ v) f := rfl

def intro (b : Body h) : C.Term h :=
  ⟨C.top ∘ b.val, fun γ => (C.comm _).trans (congrArg C.code (b.property γ))⟩

def openBody (f : C.Term h) : Body h :=
  ⟨fun γ => C.fill (h γ) (f.val γ) (f.property γ),
    fun _ => C.base _ _ _⟩

theorem open_intro (b : Body h) : C.openBody h (C.intro h b) = b := by
  apply Subtype.ext
  funext γ
  exact C.unique _ _ (((C.openBody h (C.intro h b)).property γ).trans
    (b.property γ).symm) (C.over _ _ _)

theorem eta (f : C.Term h) : C.intro h (C.openBody h f) = f :=
  Subtype.ext (funext fun γ => C.over (h γ) (f.val γ) (f.property γ))

theorem intro_pull (u : T → G) (b : Body h) :
    C.intro (h ∘ u) (b.pull u) = C.pull h u (C.intro h b) := rfl

theorem open_pull (u : T → G) (f : C.Term h) :
    C.openBody (h ∘ u) (C.pull h u f) = (C.openBody h f).pull u := rfl

/-- Application at a generalized point, i.e. on the graph of `s`. -/
def eval (f : C.Term h) (s : G → L) : G → E :=
  fun γ => (C.openBody h f).val γ (s γ)

theorem eval_typed (f : C.Term h) (s : G → L) :
    d ∘ C.eval h f s = fun γ => (h γ).family (s γ) := by
  funext γ
  exact ((project_eq_iff _ _).mp ((C.openBody h f).property γ)).1 (s γ)

theorem boundary (f : C.Term h) (a : G → K) :
    C.eval h f (j ∘ a) = fun γ => (h γ).face (a γ) := by
  funext γ
  exact ((project_eq_iff _ _).mp ((C.openBody h f).property γ)).2 (a γ)

theorem beta (b : Body h) (s : G → L) :
    C.eval h (C.intro h b) s = fun γ => b.val γ (s γ) := by
  unfold eval
  rw [C.open_intro]

theorem eval_pull (u : T → G) (f : C.Term h) (s : G → L) :
    C.eval (h ∘ u) (C.pull h u f) (s ∘ u) = C.eval h f s ∘ u := rfl

/-! ## Representation over every context map (RS A.10–12) -/

def Total := { z : G × X // q z.2 = C.name h z.1 }

def Lift (u : T → G) := { m : T → C.Total h // ∀ θ, (m θ).val.1 = u θ }

variable (u : T → G)

def lift (b : Body (h ∘ u)) : C.Lift h u :=
  let f := C.intro (h ∘ u) b
  ⟨fun θ => ⟨(u θ, f.val θ), f.property θ⟩, fun _ => rfl⟩

def read (m : C.Lift h u) : Body (h ∘ u) :=
  C.openBody (h ∘ u) ⟨fun θ => (m.val θ).val.2, fun θ =>
    (m.val θ).property.trans (congrArg (C.name h) (m.property θ))⟩

theorem read_lift (b : Body (h ∘ u)) : C.read h u (C.lift h u b) = b :=
  C.open_intro (h ∘ u) b

theorem lift_read (m : C.Lift h u) : C.lift h u (C.read h u m) = m := by
  apply Subtype.ext
  funext θ
  apply Subtype.ext
  exact Prod.ext (m.property θ).symm (C.over _ _ _)

def precomp (v : S → T) (m : C.Lift h u) : C.Lift h (u ∘ v) :=
  ⟨m.val ∘ v, fun ξ => m.property (v ξ)⟩

theorem lift_natural (v : S → T) (b : Body (h ∘ u)) :
    C.precomp h u v (C.lift h u b) = C.lift h (u ∘ v) (b.pull v) := rfl

theorem read_natural (v : S → T) (m : C.Lift h u) :
    C.read h (u ∘ v) (C.precomp h u v m) = (C.read h u m).pull v := rfl

end Classifier

end Semantics.Coherence
