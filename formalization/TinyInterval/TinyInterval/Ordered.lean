import TinyInterval.Classifier.Varying

/-! Coherent local lifts in cubical nerves of partially ordered sets. -/

universe u v w

namespace TinyInterval.Ordered

open Cell Classifier

/-- A cube in the nerve. The vertical simplex degree is discrete. -/
structure Cube (α : Type u) [LE α] (P : Cell) where
  val : Vertex P.dim → α
  mono : ∀ {x y}, Below x y → val x ≤ val y

variable {α : Type u} [LE α] {β : Type v} [LE β] {P Q : Cell}

@[ext] theorem Cube.ext {a b : Cube α P} (h : ∀ v, a.val v = b.val v) : a = b := by
  cases a
  cases b
  cases funext h
  rfl

def Cube.pull (a : Cube α P) (f : Hom Q P) : Cube α Q :=
  ⟨a.val ∘ f.cube, fun h => a.mono (f.cube_mono h)⟩

abbrev nerve (α : Type u) [LE α] : Space.{u} where
  obj P := Cube α P
  res f a := a.pull f
  res_id _ := rfl
  res_comp _ _ _ := rfl

def map (f : α → β) (h : ∀ {x y}, x ≤ y → f x ≤ f y) : Map (nerve α) (nerve β) where
  app _ a := ⟨f ∘ a.val, fun e => h (a.mono e)⟩
  natural _ _ := rfl

theorem Cube.step (l : Cube α P.next) (x : Vertex P.dim) :
    l.val (x,false) ≤ l.val (x,true) :=
  l.mono ⟨Below.refl x, fun _ => rfl⟩

/-- The bottom and either of the two remaining sides determine a triangle. -/
theorem triangle_ext (leg : Hom P.next P.next.next)
    (top : ∀ x, leg.cube (x,true) = ((x,true),true))
    {a b : Cube α P.next.next}
    (ha : a.pull (cut P) = a) (hb : b.pull (cut P) = b)
    (h : a.pull (bottom P) = b.pull (bottom P)) (k : a.pull leg = b.pull leg) : a = b := by
  have lo (x : Vertex P.dim) (i : Bool) : a.val ((x,i),false) = b.val ((x,i),false) :=
    congrArg (fun c : Cube α P.next => c.val (x,i)) h
  apply Cube.ext
  rintro ⟨⟨x,i⟩,j⟩
  cases j
  · exact lo x i
  cases i
  · let ev := fun c : Cube α P.next.next => c.val ((x,false),true)
    exact (congrArg ev ha.symm).trans ((lo x false).trans (congrArg ev hb))
  · have e : a.val (leg.cube (x,true)) = b.val (leg.cube (x,true)) :=
      congrArg (fun c : Cube α P.next => c.val (x,true)) k
    rwa [top] at e

variable {X : Space.{w}} {p : Map (nerve α) (nerve β)} {A : Map X (nerve β)}

/-- Compare the projection and uniqueness by the same horn computation. -/
theorem fill {σ : Cube β P.next.next} {l b : Cube α P.next}
    (leg : Hom P.next P.next.next) (top : ∀ x, leg.cube (x,true) = ((x,true),true))
    (fixed : leg ≫ cut P = leg) (lo : p.app _ l = σ.pull (bottom P))
    (hi : p.app _ b = σ.pull leg) (a : Cube α P.next.next)
    (ha : a.pull (cut P) = a) (low : a.pull (bottom P) = l) (high : a.pull leg = b) :
    Unique (Filler p (P := P) σ leg l b) := by
  refine ⟨a, ⟨ha, ?_, low, high⟩, ?_⟩
  · apply triangle_ext leg top
    · exact (p.natural (cut P) a).symm.trans (congrArg (p.app _) ha)
    · exact congrArg σ.pull (cut_idempotent P)
    · exact (p.natural (bottom P) a).symm.trans
        ((congrArg (p.app _) low).trans (lo.trans (congrArg σ.pull (cut_bottom P).symm)))
    · exact (p.natural leg a).symm.trans
        ((congrArg (p.app _) high).trans (hi.trans (congrArg σ.pull fixed.symm)))
  · rintro k ⟨hk, _, h, e⟩
    exact triangle_ext leg top hk ha (h.trans low.symm) (e.trans high.symm)

variable [Std.IsPartialOrder α]

/-- Extend the lower edge to a third vertex by the order relation.
The off-triangle corner is sent to the initial vertex. -/
def triangle (l : Cube α P.next) (t : Cube α P)
    (h : ∀ x, l.val (x,true) ≤ t.val x) : Cube α P.next.next where
  val z := if z.1.2 && z.2 then t.val z.1.1 else l.val z.1
  mono {x y} e := by
    split
    · next hx =>
      have hy : (y.1.2 && y.2) = true := by
        rw [Bool.and_eq_true] at hx ⊢
        exact ⟨e.1.2 hx.1, e.2 hx.2⟩
      rw [ite_eq_left hy]
      exact t.mono e.1.1
    · split
      · exact Std.le_trans (l.mono (y := (y.1.1,true)) ⟨e.1.1, fun _ => rfl⟩) (h y.1.1)
      · exact l.mono e.1

theorem triangle_fixed (l : Cube α P.next) (t : Cube α P) (h : ∀ x, l.val (x,true) ≤ t.val x) :
    (triangle l t h).pull (cut P) = triangle l t h := by
  apply Cube.ext
  rintro ⟨⟨x,i⟩,j⟩
  cases i <;> cases j <;> rfl

theorem triangle_bottom (l : Cube α P.next) (t : Cube α P) (h : ∀ x, l.val (x,true) ≤ t.val x) :
    (triangle l t h).pull (bottom P) = l := by
  apply Cube.ext
  rintro ⟨x,i⟩
  cases i <;> rfl

/-- Every map of these nerves passes the relative inner horn test. -/
theorem inner (p : Map (nerve α) (nerve β)) (A : Map X (nerve β)) : Inner p A := by
  intro P σ l b lo hi common
  change Cube α P.next at l b
  let t := b.pull (endpoint P true)
  have s (x : Vertex P.dim) : l.val (x,true) = b.val (x,false) :=
    congrArg (fun a : Cube α P => a.val x) common
  have h (x : Vertex P.dim) : l.val (x,true) ≤ t.val x := by
    rw [s]
    exact b.step x
  apply fill (far P) (fun _ => rfl) (cut_far P) lo hi (triangle l t h)
    (triangle_fixed _ _ _) (triangle_bottom _ _ _)
  apply Cube.ext
  rintro ⟨x,i⟩
  cases i
  · exact s x
  · rfl

theorem outer {σ : Cube β P.next.next} {l b : Cube α P.next}
    (lo : p.app _ l = σ.pull (bottom P)) (hi : p.app _ b = σ.pull (diagonal P))
    (common : b.pull (endpoint P false) = l.pull (endpoint P false))
    (h : ∀ x, l.val (x,true) ≤ b.val (x,true)) :
    Unique (Filler p (P := P) σ (diagonal P) l b) := by
  let t := b.pull (endpoint P true)
  apply fill (diagonal P) (fun _ => rfl) (cut_diagonal P) lo hi (triangle l t h)
    (triangle_fixed _ _ _) (triangle_bottom _ _ _)
  apply Cube.ext
  rintro ⟨x,i⟩
  cases i
  · exact congrArg (fun a : Cube α P => a.val x) common.symm
  · rfl

omit [Std.IsPartialOrder α] in
/-- A local outer horn compares the chosen endpoint with every competitor
over the same edge, including those depending on further parameters. -/
theorem least {l b : Cube α P.next} (loc : (locally p).holds P l)
    (base : p.app _ b = p.app _ l)
    (common : b.pull (endpoint P false) = l.pull (endpoint P false)) (x : Vertex P.dim) :
    l.val (x,true) ≤ b.val (x,true) := by
  have atP : LocalAt p P l := loc P (ident P)
  obtain ⟨a,⟨_,_,lo,hi⟩,_⟩ := atP b base common
  have h : a.val ((x,true),false) = l.val (x,true) :=
    congrArg (fun k : Cube α P.next => k.val (x,true)) lo
  have e : a.val ((x,true),true) = b.val (x,true) :=
    congrArg (fun k : Cube α P.next => k.val (x,true)) hi
  rw [← h, ← e]
  exact Cube.step a (x,true)

theorem local_unique {l b : Cube α P.next} (hl : (locally p).holds P l)
    (hb : (locally p).holds P b) (base : p.app _ b = p.app _ l)
    (common : b.pull (endpoint P false) = l.pull (endpoint P false)) : l = b := by
  apply Cube.ext
  rintro ⟨x,i⟩
  cases i
  · exact congrArg (fun k : Cube α P => k.val x) common.symm
  · exact Std.le_antisymm (least hl base common x) (least hb base.symm common.symm x)

/-- Move in the first parameter of the square of chosen lifts. Its 00 and
10 corners are the chosen lifts of 01 and 02. The order on the square
compares their endpoints, then locality compares with the given diagonal. -/
theorem promote (sel : Selected p (locally p) A) {x : X.obj P.next} {l : Cube α P.next}
    (over : p.app _ l = A.app _ x) (loc : (locally p).holds P l) :
    Universal p A (P := P) x l := by
  intro Q f σ low b hi common
  let k := l.pull (lift f)
  have lo : p.app _ k = A.app _ (X.res (bottom Q) σ) := by
    rw [low, A.natural, ← over]
    exact p.natural _ _
  obtain ⟨a,_,_,first,all,_⟩ := sel.square Q σ k lo ((locally p).restrict f loc)
  have second := all true false
  rw [vary_10] at second
  let g := a.pull (lift (corner Q true false))
  have comp (z : Vertex Q.dim) : k.val (z,true) ≤ g.val (z,true) := by
    have e : a.val (((z,false),false),true) = k.val (z,true) :=
      congrArg (fun t : Cube α Q.next => t.val (z,true)) first
    rw [← e]
    exact a.mono ⟨⟨⟨Below.refl z,fun _ => rfl⟩,id⟩,id⟩
  have comp' (z : Vertex Q.dim) : g.val (z,true) ≤ b.val (z,true) :=
    least (l := g) (b := b) second.2 (hi.trans second.1.1.symm)
      (common.trans second.1.2.symm) z
  apply outer (σ := A.app _ σ) (l := k) (b := b)
  · exact lo.trans (A.natural _ _)
  · exact hi.trans (A.natural _ _)
  · exact common
  · exact fun z => Std.le_trans (comp z) (comp' z)

/-- The two extra geometric hypotheses for the strict classifier, over
arbitrary parameter presheaves and for any separate fiber predicate. -/
theorem geometry (p : Map (nerve α) (nerve β)) (fiber : Test (nerve β)) (X : Space.{w}) :
    Geometry p fiber X where
  local_unique _ _ _ _ _ _ _ _ hl ll hk lk :=
    local_unique ll lk (hk.1.trans hl.1.symm) (hk.2.trans hl.2.symm)
  promote _ _ _ sel _ _ _ over loc := promote sel over loc

def classify (p : Map (nerve α) (nerve β)) (fiber : Test (nerve β)) (X : Space.{w}) :
    Classification (catTest p fiber) (fun A : Map X (nerve β) => Cocartesian p fiber A) :=
  classifyCat (geometry p fiber X)

/-- A choice at every generalized input suffices. Both relative inner
filling and uniqueness of the chosen lifts follow from the order. -/
theorem cocartesian_iff (p : Map (nerve α) (nerve β)) (fiber : Test (nerve β))
    (A : Map X (nerve β)) :
    Cocartesian p fiber A ↔ fiber.Section A ∧
      ∀ P (x : X.obj P.next) a, p.app P a = (A.app P.next x).pull (endpoint P false) →
        ∃ l, Lift p (A.app P.next x) a l ∧ (locally p).holds P l := by
  rw [← cat_iff (geometry p fiber X), cat_section]
  refine and_congr_right fun _ => ⟨fun h P x a e => ?_, fun h => ⟨inner p A, ?_⟩⟩
  · obtain ⟨l,hl,_⟩ := h.2 P x a e
    exact ⟨l,hl⟩
  · intro P x a e
    obtain ⟨l,hl,loc⟩ := h P x a e
    refine ⟨l,⟨hl,loc⟩,?_⟩
    rintro k ⟨hk,hk'⟩
    exact local_unique hk' loc (hl.1.trans hk.1.symm) (hl.2.trans hk.2.symm)

end TinyInterval.Ordered
