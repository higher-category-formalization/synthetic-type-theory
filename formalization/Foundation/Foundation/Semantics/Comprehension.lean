/-!
# Split comprehension and changes of cube and tope context

The ordinary semantic structure is a category with families (CwF).
Its terms form a presheaf of *typed* terms, with a natural map to types.
The fiber at a specified type is recovered by an equality. In particular
term substitution can be compared before choosing any transports.

Structural operations for RS §2.1 and Appendix A.5. The interface is
independent of both the classifying model and its geometric targets.
-/

namespace RSTT.Semantics

set_option autoImplicit false

universe o h t s u

/-- Arrows run from the new context to the old one. A choice of extension
represents pairs of a substitution and a term above it. -/
structure CwF where
  Con : Type o
  Hom : Con → Con → Type h
  id : (Γ : Con) → Hom Γ Γ
  comp : {Γ Δ Θ : Con} → Hom Δ Γ → Hom Θ Δ → Hom Θ Γ
  id_comp : ∀ {Γ Δ} (f : Hom Δ Γ), comp (id Γ) f = f
  comp_id : ∀ {Γ Δ} (f : Hom Δ Γ), comp f (id Δ) = f
  assoc : ∀ {Γ Δ Θ Ξ} (f : Hom Δ Γ) (g : Hom Θ Δ) (k : Hom Ξ Θ),
    comp (comp f g) k = comp f (comp g k)
  empty : Con
  drop : (Γ : Con) → Hom Γ empty
  drop_unique : ∀ {Γ} (f : Hom Γ empty), f = drop Γ

  Ty : Con → Type t
  Tm : Con → Type s
  tp : {Γ : Con} → Tm Γ → Ty Γ
  subTy : {Γ Δ : Con} → Ty Γ → Hom Δ Γ → Ty Δ
  subTm : {Γ Δ : Con} → Tm Γ → Hom Δ Γ → Tm Δ
  subTy_id : ∀ {Γ} (A : Ty Γ), subTy A (id Γ) = A
  subTm_id : ∀ {Γ} (a : Tm Γ), subTm a (id Γ) = a
  subTy_comp : ∀ {Γ Δ Θ} (A : Ty Γ) (f : Hom Δ Γ) (g : Hom Θ Δ),
    subTy (subTy A f) g = subTy A (comp f g)
  subTm_comp : ∀ {Γ Δ Θ} (a : Tm Γ) (f : Hom Δ Γ) (g : Hom Θ Δ),
    subTm (subTm a f) g = subTm a (comp f g)
  tp_subTm : ∀ {Γ Δ} (a : Tm Γ) (f : Hom Δ Γ), tp (subTm a f) = subTy (tp a) f

  extend : {Γ : Con} → Ty Γ → Con
  p : {Γ : Con} → (A : Ty Γ) → Hom (extend A) Γ
  q : {Γ : Con} → (A : Ty Γ) → Tm (extend A)
  tp_q : ∀ {Γ} (A : Ty Γ), tp (q A) = subTy A (p A)
  pair : {Γ Δ : Con} → (A : Ty Γ) → (f : Hom Δ Γ) → (a : Tm Δ) →
    tp a = subTy A f → Hom Δ (extend A)
  p_pair : ∀ {Γ Δ} (A : Ty Γ) (f : Hom Δ Γ) (a : Tm Δ) (e : tp a = subTy A f),
    comp (p A) (pair A f a e) = f
  q_pair : ∀ {Γ Δ} (A : Ty Γ) (f : Hom Δ Γ) (a : Tm Δ) (e : tp a = subTy A f),
    subTm (q A) (pair A f a e) = a
  hom_ext : ∀ {Γ Δ} (A : Ty Γ) {f g : Hom Δ (extend A)},
    comp (p A) f = comp (p A) g → subTm (q A) f = subTm (q A) g → f = g

namespace CwF

variable (M : CwF.{o,h,t,s}) {Γ Δ Θ Ξ : M.Con}

theorem pair_comp (A : M.Ty Γ) (f : M.Hom Δ Γ) (a : M.Tm Δ)
    (e : M.tp a = M.subTy A f) (g : M.Hom Θ Δ) :
    M.comp (M.pair A f a e) g =
      M.pair A (M.comp f g) (M.subTm a g) (by rw [M.tp_subTm, e, M.subTy_comp]) := by
  apply M.hom_ext A
  · rw [← M.assoc, M.p_pair, M.p_pair]
  · rw [← M.subTm_comp, M.q_pair, M.q_pair]

/-- Fiber of the presheaf of terms over a type. -/
def At (A : M.Ty Γ) := { a : M.Tm Γ // M.tp a = A }

def Section (A : M.Ty Γ) :=
  { r : M.Hom Γ (M.extend A) // M.comp (M.p A) r = M.id Γ }

variable {A : M.Ty Γ}

def graph (a : M.At A) : M.Section A :=
  ⟨M.pair A (M.id Γ) a.val (a.property.trans (M.subTy_id A).symm), M.p_pair ..⟩

def read (r : M.Section A) : M.At A :=
  ⟨M.subTm (M.q A) r.val, by rw [M.tp_subTm, M.tp_q, M.subTy_comp, r.property, M.subTy_id]⟩

@[simp] theorem read_graph (a : M.At A) : M.read (M.graph a) = a :=
  Subtype.ext (M.q_pair ..)

@[simp] theorem graph_read (r : M.Section A) : M.graph (M.read r) = r := by
  apply Subtype.ext
  apply M.hom_ext A
  · exact (M.graph (M.read r)).property.trans r.property.symm
  · exact M.q_pair ..

def reindex (a : M.At A) (f : M.Hom Δ Γ) : M.At (M.subTy A f) :=
  ⟨M.subTm a.val f, by rw [M.tp_subTm, a.property]⟩

/-- Keep an explicit source code B and equality so successive lifts can
be compared as arrows with literally the same source. -/
def lift (A : M.Ty Γ) (f : M.Hom Δ Γ) (B : M.Ty Δ) (e : B = M.subTy A f) :
    M.Hom (M.extend B) (M.extend A) :=
  M.pair A (M.comp f (M.p B)) (M.q B) (by rw [M.tp_q, ← M.subTy_comp, ← e])

variable {B : M.Ty Δ} {C : M.Ty Θ} {f : M.Hom Δ Γ} {g : M.Hom Θ Δ}

theorem p_lift (e : B = M.subTy A f) :
    M.comp (M.p A) (M.lift A f B e) = M.comp f (M.p B) := M.p_pair ..

theorem q_lift (e : B = M.subTy A f) :
    M.subTm (M.q A) (M.lift A f B e) = M.q B := M.q_pair ..

theorem lift_id (A : M.Ty Γ) :
    M.lift A (M.id Γ) A (M.subTy_id A).symm = M.id (M.extend A) := by
  apply M.hom_ext A
  · rw [M.p_lift, M.id_comp, M.comp_id]
  · rw [M.q_lift, M.subTm_id]

theorem lift_comp (e : B = M.subTy A f) (d : C = M.subTy B g) :
    M.comp (M.lift A f B e) (M.lift B g C d) =
      M.lift A (M.comp f g) C (by rw [d, e, M.subTy_comp]) := by
  apply M.hom_ext A
  · rw [← M.assoc, M.p_lift, M.assoc, M.p_lift, M.p_lift, M.assoc]
  · rw [← M.subTm_comp, M.q_lift, M.q_lift, M.q_lift]

/-- Substituting for the newest variable commutes with reindexing. -/
theorem lift_graph (a : M.At A) (f : M.Hom Δ Γ) :
    M.comp (M.lift A f _ rfl) (M.graph (M.reindex a f)).val =
      M.comp (M.graph a).val f := by
  apply M.hom_ext A
  · rw [← M.assoc, M.p_lift, M.assoc, (M.graph _).property, M.comp_id,
      ← M.assoc, (M.graph _).property, M.id_comp]
  · rw [← M.subTm_comp, M.q_lift, ← M.subTm_comp]
    simp only [graph, reindex, M.q_pair]

/-- The square with horizontal lift and vertical projections is cartesian.
The universal property quantifies over every test context Ξ. -/
theorem lift_pullback (e : B = M.subTy A f) (u : M.Hom Ξ Δ) (v : M.Hom Ξ (M.extend A))
    (comm : M.comp f u = M.comp (M.p A) v) :
    ∃ w : M.Hom Ξ (M.extend B),
      M.comp (M.p B) w = u ∧ M.comp (M.lift A f B e) w = v ∧
      ∀ z, M.comp (M.p B) z = u → M.comp (M.lift A f B e) z = v → z = w := by
  have h : M.tp (M.subTm (M.q A) v) = M.subTy B u := by
    rw [M.tp_subTm, M.tp_q, e, M.subTy_comp, M.subTy_comp, comm]
  refine ⟨M.pair B u (M.subTm (M.q A) v) h, M.p_pair .., ?_, ?_⟩
  · apply M.hom_ext A
    · rw [← M.assoc, M.p_lift, M.assoc, M.p_pair, comm]
    · rw [← M.subTm_comp, M.q_lift, M.q_pair]
  · intro z hz hv
    apply M.hom_ext B
    · rw [M.p_pair, hz]
    · rw [M.q_pair, ← hv, ← M.subTm_comp, M.q_lift]

/-! ## Reindexing an arbitrary dependent suffix -/

/-- A suffix over Γ ending at X. Each type can depend on the entire prefix. -/
inductive Tel (Γ : M.Con) : M.Con → Type (max o t) where
  | nil : Tel Γ Γ
  | snoc {X : M.Con} : Tel Γ X → (D : M.Ty X) → Tel Γ (M.extend D)

variable {M} {X Y Z : M.Con}

def Tel.proj {X : M.Con} : M.Tel Γ X → M.Hom X Γ
  | .nil => M.id Γ
  | .snoc S D => M.comp S.proj (M.p D)

/-- Keeping the dependent data in one record allows strict equality of
the entire new telescope and the map back to the old total context. -/
structure Change (M : CwF.{o,h,t,s}) (Δ X : M.Con) where
  total : M.Con
  suffix : M.Tel Δ total
  map : M.Hom total X

def Change.snoc (r : M.Change Δ X) (D : M.Ty X) : M.Change Δ (M.extend D) :=
  ⟨_, .snoc r.suffix (M.subTy D r.map), M.lift D r.map _ rfl⟩

def Tel.rebase {X : M.Con} (f : M.Hom Δ Γ) : M.Tel Γ X → M.Change Δ X
  | .nil => ⟨Δ, .nil, f⟩
  | .snoc S D => (S.rebase f).snoc D

/-- A second base change applied to the first result. -/
def Change.again (r : M.Change Δ X) (g : M.Hom Θ Δ) : M.Change Θ X :=
  let s := r.suffix.rebase g
  ⟨s.total, s.suffix, M.comp r.map s.map⟩

private theorem Change.snoc_eq (r : M.Change Δ X) (D : M.Ty X) (E : M.Ty r.total)
    (e : E = M.subTy D r.map) :
    r.snoc D = ⟨_, .snoc r.suffix E, M.lift D r.map E e⟩ := by
  subst E
  rfl

theorem Tel.rebase_id (S : M.Tel Γ X) : S.rebase (M.id Γ) = ⟨X, S, M.id X⟩ := by
  induction S with
  | nil => rfl
  | snoc T D ih =>
    rw [rebase, ih, Change.snoc_eq _ D D (M.subTy_id D).symm]
    simp only [M.lift_id]

theorem Change.snoc_again (r : M.Change Δ X) (D : M.Ty X) (g : M.Hom Θ Δ) :
    (r.snoc D).again g = (r.again g).snoc D := by
  rw [Change.snoc_eq (r.again g) D _ (M.subTy_comp D r.map (r.suffix.rebase g).map)]
  simp only [again, snoc, Tel.rebase, M.lift_comp]

theorem Tel.rebase_comp (S : M.Tel Γ X) (f : M.Hom Δ Γ) (g : M.Hom Θ Δ) :
    S.rebase (M.comp f g) = (S.rebase f).again g := by
  induction S with
  | nil => rfl
  | snoc T D ih => rw [rebase, rebase, ih, Change.snoc_again]

/-- The projection square commutes and factors every compatible pair
of substitutions uniquely, also for arbitrary test contexts. -/
structure Cartesian (M : CwF.{o,h,t,s}) {Γ Δ X Y : M.Con}
    (f : M.Hom Δ Γ) (p : M.Hom X Γ) (q : M.Hom Y Δ) (k : M.Hom Y X) : Prop where
  comm : M.comp p k = M.comp f q
  factor : ∀ {Ξ : M.Con} (u : M.Hom Ξ Δ) (v : M.Hom Ξ X), M.comp f u = M.comp p v →
    ∃ w : M.Hom Ξ Y, M.comp q w = u ∧ M.comp k w = v ∧
      ∀ z, M.comp q z = u → M.comp k z = v → z = w

theorem Cartesian.paste {p : M.Hom X Γ} {q : M.Hom Y Δ} {k : M.Hom Y X}
    {p' : M.Hom Z X} {q' : M.Hom Ξ Y} {k' : M.Hom Ξ Z}
    (a : M.Cartesian f p q k) (b : M.Cartesian k p' q' k') :
    M.Cartesian f (M.comp p p') (M.comp q q') k' := by
  constructor
  · rw [M.assoc, b.comm, ← M.assoc, a.comm, M.assoc]
  intro W u v e
  rw [M.assoc] at e
  obtain ⟨x, hx, cx, ux⟩ := a.factor u (M.comp p' v) e
  obtain ⟨y, hy, cy, uy⟩ := b.factor x v cx
  refine ⟨y, by rw [M.assoc, hy, hx], cy, ?_⟩
  intro z hz cz
  apply uy z _ cz
  apply ux
  · rw [← M.assoc, hz]
  · rw [← M.assoc, ← b.comm, M.assoc, cz]

/-- A mixed substitution consists uniquely of a change of base followed
by an ordinary substitution into the reindexed telescope. -/
theorem Tel.cartesian (S : M.Tel Γ X) (f : M.Hom Δ Γ) :
    M.Cartesian f S.proj (S.rebase f).suffix.proj (S.rebase f).map := by
  induction S with
  | nil =>
    refine ⟨(M.id_comp f).trans (M.comp_id f).symm, ?_⟩
    intro W u v e
    exact ⟨u, M.id_comp _, e.trans (M.id_comp _), fun z hz _ => (M.id_comp z).symm.trans hz⟩
  | snoc T D ih =>
    exact ih.paste (p' := M.p D) (q' := M.p (M.subTy D (T.rebase f).map))
      (k' := M.lift D (T.rebase f).map _ rfl)
      ⟨M.p_lift rfl, fun u v e => M.lift_pullback rfl u v e⟩

end CwF

end RSTT.Semantics
