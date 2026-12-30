import TinyInterval.Reflection

/-! # The chain sieve detects exactly linearly ordered cubical images

The intermediate retract can be chosen inside the target cube. Its
simplicial coordinate is the identity in every degree.
-/

namespace TinyInterval.Reflection
open Cell

private theorem trans {n : Nat} {x y z : Vertex n} (h : Below x y) (k : Below y z) :
    Below x z := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih h.1 k.1, fun e => k.2 (h.2 e)⟩

private theorem antisymm {n : Nat} {x y : Vertex n} (h : Below x y) (k : Below y x) :
    x = y := by
  induction n with
  | zero => exact Subsingleton.elim (α := Unit) x y
  | succ n ih =>
    apply Prod.ext (ih h.1 k.1)
    have e : x.2 = true ↔ y.2 = true := ⟨h.2, k.2⟩
    simpa using e

private def origin : (n : Nat) → Vertex n
  | 0 => ()
  | n + 1 => (origin n, false)

private theorem least {n : Nat} (x : Vertex n) : Below (origin n) x := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih x.1, by simp [origin]⟩

@[instance_reducible] private def compareVertices : {n : Nat} → (x y : Vertex n) → Decidable (Below x y)
  | 0, _, _ => isTrue trivial
  | n + 1, x, y => by
    letI := compareVertices x.1 y.1
    change Decidable (Below x.1 y.1 ∧ (x.2 = true → y.2 = true))
    infer_instance

attribute [local instance] compareVertices

/-- Maximize over a Boolean cube by first maximizing on its two faces. -/
private def greatest {m n : Nat} (g : Vertex n → Vertex m)
    (h : ∀ x y, Below (g x) (g y) ∨ Below (g y) (g x)) :
    {z : Vertex n // ∀ i, Below (g i) (g z)} := by
  induction n with
  | zero =>
    refine ⟨(), fun i => ?_⟩
    cases i
    exact Below.refl _
  | succ n ih =>
    let a := ih (fun x => g (x,false)) (fun _ _ => h _ _)
    let b := ih (fun x => g (x,true)) (fun _ _ => h _ _)
    if e : Below (g (a.val,false)) (g (b.val,true)) then
      refine ⟨(b.val,true), ?_⟩
      rintro ⟨i,_|_⟩
      · exact trans (a.property i) e
      · exact b.property i
    else
      refine ⟨(a.val,false), ?_⟩
      rintro ⟨i,_|_⟩
      · exact a.property i
      · exact trans (b.property i) ((h _ _).resolve_left e)

variable {Q P : Cell} (f : Hom Q P)
  (h : ∀ x y, Below (f.cube x) (f.cube y) ∨ Below (f.cube y) (f.cube x))

/-- Replace ineligible inputs by the least vertex before maximizing.
The result is below the given vertex or is the fallback least input. -/
private def floorIndex (z : Vertex P.dim) :
    {i : Vertex Q.dim //
      (∀ j, Below (f.cube j) z → Below (f.cube j) (f.cube i)) ∧
        (Below (f.cube i) z ∨ i = origin _)} := by
  let clip := fun i => if Below (f.cube i) z then i else origin _
  let a := greatest (fun i => f.cube (clip i)) (fun _ _ => h _ _)
  refine ⟨clip a.val, ?_, ?_⟩
  · intro j hj
    have e : clip j = j := by simp [clip, hj]
    exact e ▸ a.property j
  · unfold clip
    split
    · exact .inl (by assumption)
    · exact .inr rfl

/-- Round down in the image chain, using its minimum when necessary. -/
def chainProjection : Hom P P where
  cube z := f.cube (floorIndex f h z).val
  simplex := id
  cube_mono {x y} e := by
    rcases (floorIndex f h x).property.2 with hx | hx
    · exact (floorIndex f h y).property.1 _ (trans hx e)
    · rw [hx]
      exact f.cube_mono (least _)
  simplex_mono e := e

theorem chainProjection_fixes (i : Vertex Q.dim) :
    (chainProjection f h).cube (f.cube i) = f.cube i := by
  let a := floorIndex f h (f.cube i)
  refine antisymm ?_ (a.property.1 i (Below.refl _))
  change Below (f.cube a.val) (f.cube i)
  rcases a.property.2 with hi | hi
  · exact hi
  · rw [hi]
    exact f.cube_mono (least _)

theorem chainProjection_chain : Chain (chainProjection f h) :=
  ⟨Hom.ext (fun _ => chainProjection_fixes f h _) (fun _ => rfl), fun _ _ => h _ _⟩

theorem probe_iff (f : Hom Q P) :
    Probe f ↔ ∀ x y, Below (f.cube x) (f.cube y) ∨ Below (f.cube y) (f.cube x) := by
  constructor
  · rintro ⟨S,i,e,j,he,rfl⟩ x y
    exact (he.2 (i.cube x) (i.cube y)).imp j.cube_mono j.cube_mono
  · intro ht
    exact ⟨P, f, chainProjection f ht, ident P, chainProjection_chain f ht,
      Hom.ext (fun i => (chainProjection_fixes f ht i).symm) (fun _ => rfl)⟩

end TinyInterval.Reflection
