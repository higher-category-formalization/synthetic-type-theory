import FlatParameters.ComparisonSorting

/-! Insert one coordinate in a sorted list. Four parallel probes
share the same positions for all original coordinates, including
when the original evaluation order differs from the sorted order. -/
namespace RSTT.FlatParameters.Probes.Descent
open TT Derivation.GluingHorn Threshold Points
set_option maxRecDepth 20000
set_option maxHeartbeats 2800000
variable {Γ : Env} {x y z : Expr} {p q : List Expr} {n : Nat}

structure Quad where
  l : Expr
  u : Expr
  h : Expr
  b : Expr

def Quad.tag (v x : Expr) : Quad := ⟨x,x,v,v⟩
def Quad.mark (u l : Expr) : Quad := ⟨l,u,.basic .hi,.basic .lo⟩

theorem select (t : Fin n → Quad)
    (h : ∀ x ∈ p, ∃ i, (t i).l = x ∧ (t i).u = x ∧ (t i).h = (t i).b) :
    ∃ d : List (Fin n), d.map (Quad.l ∘ t) = p ∧ d.map (Quad.u ∘ t) = p ∧
      d.map (Quad.h ∘ t) = d.map (Quad.b ∘ t) := by
  induction p with
  | nil => exact ⟨[],rfl,rfl,rfl⟩
  | cons x p ih =>
    obtain ⟨i,hi,hj,hk⟩ := h x (List.mem_cons_self ..)
    obtain ⟨d,l,u,e⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    exact ⟨i::d,by rw [List.map_cons,l,Function.comp_apply,hi],
      by rw [List.map_cons,u,Function.comp_apply,hj],
      by rw [List.map_cons,List.map_cons,e,Function.comp_apply,Function.comp_apply,hk]⟩

structure Slots (Γ : Env) (n : Nat) (p : List Expr) (u l : Expr) where
  lower : Fin n → Expr
  upper : Fin n → Expr
  high : Fin n → Expr
  low : Fin n → Expr
  lowerTyped : Point Γ (List.ofFn lower)
  upperTyped : Point Γ (List.ofFn upper)
  highTyped : Point (Γ.lock .flat) (List.ofFn high)
  lowTyped : Point (Γ.lock .flat) (List.ofFn low)
  lowerChain : Chain Γ (List.ofFn lower)
  upperChain : Chain Γ (List.ofFn upper)
  highChain : Chain Γ (List.ofFn high)
  lowChain : Chain Γ (List.ofFn low)
  gap : Fin n
  atLower : lower gap = l
  atUpper : upper gap = u
  atHigh : high gap = .basic .hi
  atLow : low gap = .basic .lo
  positions : List (Fin n)
  readLower : positions.map lower = p
  readUpper : positions.map upper = p
  sameVertex : positions.map high = positions.map low

def extremes (a b : List Expr) (i : Expr) :=
  (a.map (fun _ => Expr.basic .hi)) ++ i :: (b.map (fun _ => Expr.basic .lo))

theorem extremeTyped {i : Expr} (a b : List Expr) (hi : Judges Γ i eye) :
    Point Γ (extremes a b i) := by
  intro j hj
  rcases List.mem_append.mp hj with h | h
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    exact .basic .hi
  · rcases List.mem_cons.mp h with rfl | h
    · exact hi
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
      exact .basic .lo

theorem extremeChain {i : Expr} (a b : List Expr) (hi : Judges Γ i eye) :
    Chain Γ (extremes a b i) := by
  induction a with
  | nil =>
    apply List.pairwise_cons.mpr
    refine ⟨?_, ?_⟩
    · intro j hj
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hj
      exact ⟨_, botLe hi⟩
    · apply List.pairwise_map.mpr
      exact List.pairwise_of_forall (fun _ _ => Above.refl (.basic .lo))
  | cons x a ih =>
    apply List.pairwise_cons.mpr
    exact ⟨fun j hj => ⟨_, leTop (extremeTyped a b hi j hj)⟩, ih⟩

theorem slots {l u : Expr} (a b : List Expr) (m : p.Perm (a ++ b))
    (hl : Point Γ (a ++ l::b)) (hu : Point Γ (a ++ u::b))
    (cl : Chain Γ (a ++ l::b)) (cu : Chain Γ (a ++ u::b)) :
    Nonempty (Slots Γ (p.length + 1) p u l) := by
  let v := (a.map (Quad.tag (.basic .hi))) ++ Quad.mark u l :: (b.map (Quad.tag (.basic .lo)))
  have len : v.length = p.length + 1 := by
    simp only [v,List.length_append,List.length_map,List.length_cons,m.length_eq,Nat.add_assoc]
  let t : Fin (p.length + 1) → Quad := fun i => v.get (i.cast len.symm)
  have rows : List.ofFn t = v := by
    apply List.ext_getElem (by rw [List.length_ofFn,len])
    intro i hi hj
    rw [List.getElem_ofFn]
    rfl
  have get (x : Quad) (h : x ∈ v) : ∃ i, t i = x := by
    rw [← rows] at h
    exact List.mem_ofFn.mp h
  obtain ⟨k,hk⟩ := get (Quad.mark u l) (List.mem_append_right _ (List.mem_cons_self ..))
  have h : ∀ x ∈ p, ∃ i, (t i).l = x ∧ (t i).u = x ∧ (t i).h = (t i).b := by
    intro x hx
    rcases List.mem_append.mp (m.mem_iff.mp hx) with ha | hb
    · obtain ⟨i,hi⟩ := get _ (List.mem_append_left _ (List.mem_map_of_mem ha))
      exact ⟨i, by rw [hi]; rfl, by rw [hi]; rfl, by rw [hi]; rfl⟩
    · obtain ⟨i,hi⟩ := get _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hb)))
      exact ⟨i, by rw [hi]; rfl, by rw [hi]; rfl, by rw [hi]; rfl⟩
  obtain ⟨d,h₁,h₂,h₃⟩ := select t h
  have eqs (f : Quad → Expr) : List.ofFn (f ∘ t) = v.map f := by
    rw [← rows,List.map_ofFn]
  have lrow : List.ofFn (Quad.l ∘ t) = a ++ l::b := by
    rw [eqs]; simp only [v,List.map_append,List.map_map,List.map_cons,Function.comp_def,Quad.tag,Quad.mark]
    change a.map id ++ l :: b.map id = _
    rw [List.map_id,List.map_id]
  have urow : List.ofFn (Quad.u ∘ t) = a ++ u::b := by
    rw [eqs]; simp only [v,List.map_append,List.map_map,List.map_cons,Function.comp_def,Quad.tag,Quad.mark]
    change a.map id ++ u :: b.map id = _
    rw [List.map_id,List.map_id]
  have hrow : List.ofFn (Quad.h ∘ t) = extremes a b (.basic .hi) := by
    rw [eqs]; simp only [v,List.map_append,List.map_map,List.map_cons]; rfl
  have brow : List.ofFn (Quad.b ∘ t) = extremes a b (.basic .lo) := by
    rw [eqs]; simp only [v,List.map_append,List.map_map,List.map_cons]; rfl
  exact ⟨⟨Quad.l ∘ t, Quad.u ∘ t, Quad.h ∘ t, Quad.b ∘ t, lrow.symm ▸ hl, urow.symm ▸ hu,
    hrow.symm ▸ extremeTyped a b (.basic .hi), brow.symm ▸ extremeTyped a b (.basic .lo),
    lrow.symm ▸ cl, urow.symm ▸ cu, hrow.symm ▸ extremeChain a b (.basic .hi),
    brow.symm ▸ extremeChain a b (.basic .lo), k,
    congrArg Quad.l hk, congrArg Quad.u hk, congrArg Quad.h hk, congrArg Quad.b hk,d,h₁,h₂,h₃⟩⟩

end RSTT.FlatParameters.Probes.Descent
