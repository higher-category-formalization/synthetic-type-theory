import FlatParameters.ComparisonReadings
import FlatParameters.Clipped

/-! Each of the four slot readings is computed on the same
concrete simplex. A flat test on its chosen coordinates generates
the two disjunctions used in finite vertex detection. -/
namespace RSTT.FlatParameters.Probes.Descent
open TT Threshold Points Transpose
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000
variable {Γ : Env} {f g x y u l : Expr} {n : Nat} {s t : Fin n → Expr} {p q : List Expr}

theorem atSlot (d : List (Fin n)) (j : Fin n) (hf : Judges Γ f (cubes d.length eye))
    (hs : Point Γ (List.ofFn s)) (hc : Chain Γ (List.ofFn s)) :
    Equal Γ (.two .app (test d j f) (value (List.ofFn s) (Clipped.clip n)))
      (orderedPair (value (d.map s) f) (s j)) := by
  have z : Judges Γ (value (List.ofFn s) (Clipped.clip n)) (Clipped.shape n) :=
    valueTyped hs (by rw [List.length_ofFn]; exact Clipped.clipTyped _ n)
  exact evaluateTest d j hf hs z (Clipped.atChain s hs hc)

theorem checkedSample (units : Comparison.Units Γ) (e : Comparison.Tests units (Clipped.shape n))
    (d : List (Fin n)) (j : Fin n) (hf : Judges (Γ.lock .flat) f (cubes d.length eye))
    (hs : Point Γ (List.ofFn s)) (hc : Chain Γ (List.ofFn s))
    (ht : Point Γ (List.ofFn t)) (hk : Chain Γ (List.ofFn t)) :
    ∃ a : Sample Γ (value (d.map s) f) (s j) (value (d.map t) f) (t j), Comparison.Tests units a.shape := by
  exact ⟨⟨Clipped.shape n,test d j f,Clipped.clip n,List.ofFn s,List.ofFn t,
    by rw [List.length_ofFn,List.length_ofFn],hs,ht,Clipped.shapeTyped _ _,testTyped d j hf,
    by rw [List.length_ofFn]; exact Clipped.clipTyped _ _,atSlot d j hf.fromLock hs hc,
    atSlot d j hf.fromLock ht hk⟩,e⟩

theorem unlocked (hp : Point (Γ.lock .flat) p) : Point Γ p := fun i hi => (hp i hi).fromLock

def flatOrders (Γ : Env) (n : Nat) (f g : Expr) :=
  ∀ v : List Expr, v.length = n → Point (Γ.lock .flat) v →
    ∃ z, Judges Γ z (below (value v f) (value v g))

theorem fromSlots (units : Comparison.Units Γ) (e : Comparison.Tests units (Clipped.shape n))
    (hf : Judges (Γ.lock .flat) f (cubes p.length eye))
    (hg : Judges (Γ.lock .flat) g (cubes p.length eye))
    (hv : flatOrders Γ p.length f g) (i : Slots Γ n p u l) :
    Nonempty (Insertion units (value p f) (value p g) u l) := by
  have len : i.positions.length = p.length := by
    simpa only [List.length_map] using congrArg List.length i.readLower
  have h := pointSelect (pointAt i.highTyped) i.positions
  have w := hv (i.positions.map i.high) (by rw [List.length_map,len]) h
  rw [← len] at hf hg
  have a := checkedSample units e i.positions i.gap hf i.lowerTyped i.lowerChain
    (unlocked i.highTyped) i.highChain
  have b := checkedSample units e i.positions i.gap hg (unlocked i.lowTyped) i.lowChain
    i.upperTyped i.upperChain
  rw [i.atLower,i.atHigh,i.readLower] at a
  rw [i.atLow,i.atUpper,i.readUpper,← i.sameVertex] at b
  obtain ⟨v,hv⟩ := a
  obtain ⟨z,hz⟩ := b
  exact ⟨⟨_,_,(readTyped (pointAt i.highTyped) i.positions hf).fromLock,
    (readTyped (pointAt i.highTyped) i.positions hg).fromLock,w,v,z,hv,hz⟩⟩

theorem onFlag (units : Comparison.Units Γ)
    (e : Comparison.Tests units (Clipped.shape (p.length + 1)))
    (hf : Judges (Γ.lock .flat) f (cubes p.length eye))
    (hg : Judges (Γ.lock .flat) g (cubes p.length eye))
    (hv : flatOrders Γ p.length f g) (hp : Point Γ p) (m : p.Perm q) (c : Chain Γ q) :
    ∃ z, Judges Γ z (below (value p f) (value p g)) := by
  refine vertexDetection units (valueTyped hp hf.fromLock) (valueTyped hp hg.fromLock)
    (pointPerm hp m) (monoAdjacent ?_ (allSlots m hp c))
  intro i j h
  obtain ⟨v⟩ := h
  exact fromSlots units e hf hg hv v

end RSTT.FlatParameters.Probes.Descent
