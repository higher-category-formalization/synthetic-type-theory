import TinyInterval.Chains

/-! The single comparison cover generates descent for every finite
list of comparisons. The simplex degree acts throughout. -/
universe u

namespace TinyInterval.Reflection
open Cell
variable {P Q R : Cell} {X : Space.{u}}

structure Sieve (P : Cell) where
  mem : ∀ {Q}, Hom Q P → Prop
  pre : ∀ {Q R} {f : Hom Q P}, mem f → ∀ a : Hom R Q, mem (a ≫ f)

abbrev Sieve.space (S : Sieve P) : Space.{0} where
  obj Q := { f : Hom Q P // S.mem f }
  res a f := ⟨a ≫ f.val,S.pre f.property a⟩
  res_id _ := rfl
  res_comp _ _ _ := rfl

def Sieve.pull (S : Sieve P) (f : Hom Q P) : Sieve Q :=
  ⟨fun a => S.mem (a ≫ f),fun h b => S.pre h b⟩

def Sieve.base (S : Sieve P) (f : Hom Q P) : Map (S.pull f).space S.space :=
  ⟨fun _ a => ⟨a.val ≫ f,a.property⟩,fun _ _ => rfl⟩

def Matches {S : Sieve P} (t : Map S.space X) (x : X.obj P) :=
  ∀ (Q : Cell) (f : Hom Q P) (h : S.mem f), X.res f x = t.app Q ⟨f,h⟩

def Descent (X : Space) (S : Sieve P) := ∀ t : Map S.space X,
  ∃ x, Matches (S:=S) t x ∧ ∀ y, Matches (S:=S) t y → y = x

def chains (P : Cell) : Sieve P := ⟨Probe,fun h a => h.pre a⟩

theorem local_iff : Local X ↔ ∀ P, Descent X (chains P) := by
  constructor
  · intro h P t
    obtain ⟨x,e,k⟩ := h P t
    exact ⟨x,fun Q f hf => congrArg (fun u : Map (sieve P) X => Map.app u Q ⟨f,hf⟩) e,
      fun y v => k y (Map.ext fun Q a => v Q a.val a.property)⟩
  · intro h P t
    obtain ⟨x,e,k⟩ := h P t
    exact ⟨x,Map.ext fun Q a => e Q a.val a.property,
      fun y v => k y (fun Q f hf => congrArg (fun u : Map (sieve P) X => Map.app u Q ⟨f,hf⟩) v)⟩

theorem Descent.ext {S : Sieve P} (d : Descent X S) (x y : X.obj P)
    (h : ∀ Q (f : Hom Q P), S.mem f → X.res f x = X.res f y) : x = y := by
  let t : Map S.space X := ⟨fun _ a => X.res a.val y,fun f a => (X.res_comp f a.val y).symm⟩
  obtain ⟨_,_,w⟩ := d t
  exact (w x (fun Q f hf => h Q f hf)).trans (w y (fun _ _ _ => rfl)).symm

theorem dense (h : Local X) (S : Sieve P) (k : ∀ {Q} (f : Hom Q P), Probe f → S.mem f) :
    Descent X S := by
  intro t
  let i : Map (sieve P) S.space := ⟨fun _ a => ⟨a.val,k a.val a.property⟩,fun _ _ => rfl⟩
  obtain ⟨x,e,u⟩ := (local_iff.mp h P) (t.comp i)
  refine ⟨x,?_,fun y v => u y (fun Q f hf => v Q f (k f hf))⟩
  intro Q f hf
  apply (local_iff.mp h Q).ext
  intro R g hg
  exact (X.res_comp g f x).trans ((e R _ (Probe.post hg f)).trans (t.natural g ⟨f,hf⟩))

theorem combine (S T : Sieve P) (d : Descent X T)
    (further : ∀ {Q} (f : Hom Q P), T.mem f → Descent X (S.pull f))
    (stable : ∀ {Q} (f : Hom Q P), Descent X (T.pull f)) : Descent X S := by
  intro t
  let g (Q : Cell) (a : T.space.obj Q) :=
    (further a.val a.property (t.comp (S.base a.val))).choose
  have m (Q : Cell) (a : T.space.obj Q) :
      Matches (S:=S.pull a.val) (t.comp (S.base a.val)) (g Q a) :=
    (further a.val a.property _).choose_spec.1
  let v : Map T.space X := ⟨g,by
    intro Q R b a
    apply (further (b ≫ a.val) (T.pre a.property b)).ext
    intro K c h
    exact (m Q _ K c h).trans ((m R a K (c ≫ b) h).symm.trans (X.res_comp c b _).symm)⟩
  obtain ⟨x,hx,uniq⟩ := d v
  refine ⟨x,?_,?_⟩
  · intro Q a ha
    apply (stable a).ext
    intro R b hb
    have z := hx R (b ≫ a) hb
    have w := m R ⟨b ≫ a,hb⟩ R (ident R) (S.pre ha b)
    exact (X.res_comp b a x).trans (z.trans
      ((X.res_id _).symm.trans (w.trans (t.natural b ⟨a,ha⟩))))
  · intro y hy
    apply uniq
    intro Q a ha
    apply (further a ha).ext
    intro R b hb
    exact (X.res_comp b a y).trans ((hy R (b ≫ a) hb).trans (m Q ⟨a,ha⟩ R b hb).symm)

abbrev Pair (P : Cell) := Coord P × Coord P

def LeOver (f : Hom Q P) (i j : Coord P) :=
  ∀ x, i.val (f.cube x) = true → j.val (f.cube x) = true

def cover (p : Pair P) : Sieve P where
  mem f := LeOver f p.1 p.2 ∨ LeOver f p.2 p.1
  pre h a := h.imp (fun e x => e (a.cube x)) (fun e x => e (a.cube x))

def cutPair (a : Hom Q P) (p : Pair P) : Pair Q := (p.1.pull a,p.2.pull a)

def Simplicial (X : Space) := ∀ (P : Cell) (p : Pair P), Descent X (cover p)

theorem many (h : Simplicial X) (n : Nat) (cs : List (Pair P)) (len : cs.length ≤ n) (S : Sieve P)
    (enough : ∀ {Q} (f : Hom Q P), (∀ p ∈ cs, (cover p).mem f) → S.mem f) :
    Descent X S := by
  induction n generalizing P with
  | zero =>
      have e := enough (ident P) (by simp at len; simp [len])
      intro t
      refine ⟨t.app P ⟨ident P,e⟩, fun _ f _ => (t.natural f ⟨ident P,e⟩).symm,?_⟩
      exact fun y hy => (X.res_id y).symm.trans (hy P _ e)
  | succ n ih =>
    cases cs with
    | nil => exact ih [] (by simp) S enough
    | cons p cs =>
      refine combine S (cover p) (h P p) ?_ (fun f => h _ (cutPair f p))
      intro Q a ha
      apply ih (cs.map (cutPair a)) (by simpa using len) (S.pull a)
      intro R b hb
      apply enough
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact (cover q).pre ha b
      · exact hb (cutPair a q) (List.mem_map.mpr ⟨q,hq,rfl⟩)

theorem probe_cover (p : Pair P) (f : Hom Q P) (h : Probe f) : (cover p).mem f := by
  by_cases e : LeOver f p.1 p.2
  · exact Or.inl e
  · right
    intro y j
    apply Classical.byContradiction
    intro n
    apply e
    intro x i
    rcases (probe_iff f).mp h x y with l | g
    · exact (n (p.1.mono l i)).elim
    · exact p.2.mono g j

def axes : (P : Cell) → List (Coord P)
| ⟨0,_⟩ => []
| ⟨n+1,d⟩ => axis ⟨n,d⟩ :: (axes ⟨n,d⟩).map (fun c => c.pull (drop ⟨n,d⟩))

theorem detect (P : Cell) (x y : Vertex P.dim)
    (h : ∀ i ∈ axes P, i.val x = true → i.val y = true) : Below x y := by
  obtain ⟨n,d⟩ := P
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [axes] at h
    refine ⟨ih x.1 y.1 ?_,h (axis ⟨n,d⟩) (List.mem_cons_self ..)⟩
    intro i hi
    exact h (i.pull (drop ⟨n,d⟩))
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,hi,rfl⟩))

def comparisons (P : Cell) : List (Pair P) := (axes P).flatMap fun i => (axes P).map (i,·)

theorem comparable (f : Hom Q P) (h : ∀ p ∈ comparisons P, (cover p).mem f) : Probe f := by
  apply (probe_iff f).mpr
  intro x y
  by_cases e : Below (f.cube x) (f.cube y)
  · exact .inl e
  · right
    apply detect
    intro j hj v
    apply Classical.byContradiction
    intro n
    apply e
    apply detect
    intro i hi u
    have a := h (i,j) (List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨j,hj,rfl⟩⟩)
    rcases a with l | g
    · exact (n (l x u)).elim
    · exact g y v

/-- Strict unique extension from the comparability locus of every
two interval coordinates is precisely locality for the chain sieve. -/
theorem simplicial_iff : Simplicial X ↔ Local X := by
  refine ⟨fun h => local_iff.mpr fun P => ?_,fun h _ p => dense h _ (probe_cover p)⟩
  exact many h _ (comparisons P) (Nat.le_refl _) _ (fun f => comparable f)

theorem simplicial_L (X : Space) : Simplicial (L X) := simplicial_iff.mpr (local_L X)

theorem reflect_into (h : Simplicial X) {Y : Space} (f : Map Y X) :
    ∃ g : Map (L Y) X, g.comp (eta Y) = f ∧ ∀ k, k.comp (eta Y) = f → k = g :=
  universal (simplicial_iff.mp h) f

end TinyInterval.Reflection
