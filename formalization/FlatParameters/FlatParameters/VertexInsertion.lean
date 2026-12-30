import FlatParameters.VertexChain

/-! A pair of readings from a simplex, with paths identifying the
values at the supplied points. The comparison is derived through
the reflection units and the A8 computation. -/
namespace RSTT.FlatParameters.Probes.Threshold
open TT Transpose LICS.Mode Points Comparison
set_option maxRecDepth 26000
set_option maxHeartbeats 3700000
variable {Γ : Env} {x y u l c d t v r s : Expr}

def orderedPair (x y : Expr) := Expr.pack B x y
theorem pairTyped (hx : Judges Γ x eye) (hy : Judges Γ y eye) :
    Judges Γ (orderedPair x y) B := .pack (BTyped _) hx hy

theorem belowTyped (hx : Judges Γ x eye) (hy : Judges Γ y eye) :
    Judges Γ (below x y) (.univ 0) :=
  .ident (.basic .interval) (((Judges.basic .meet).applyFn hx).applyFn hy) hx

theorem unpackUp (x y : Expr) : Conv (.two .app Points.up (orderedPair x y)) (below x y) := by
  apply Conv.trans .beta
  exact .two (.two (.two (.refl _) .fst) .snd) .fst

theorem unpackDown (x y : Expr) : Conv (.two .app down (orderedPair x y)) (below y x) := by
  apply Conv.trans .beta
  exact .two (.two (.two (.refl _) .snd) .fst) .snd

def first (r : Expr) := disjoin (.two .app Points.up (.var 0)) (.two .app down (r.wk 0))
def other (v : Expr) := disjoin (.two .app Points.up (v.wk 0)) (.two .app down (.var 0))

theorem readPair (hx : Judges Γ x eye) (hy : Judges Γ y eye) (hc : Judges Γ c eye)
    (hd : Judges Γ d eye) (ht : Judges Γ t B) (hv : Judges Γ v B)
    (hs : Judges Γ s (.two .ident t (orderedPair x y)))
    (hr : Judges Γ r (.two .ident v (orderedPair c d)))
    {w : Expr} (hw : Judges Γ w (reading t v)) :
    ∃ h, Judges Γ h (disjoin (below x y) (below d c)) := by
  have m := BTyped Γ
  have a := pairTyped hx hy
  have b := pairTyped hc hd
  have z : Judges (Γ.bind B) (first v) (.univ 0) :=
    .trunc (.sum ((upTyped _).applyFn .here) ((downTyped _).applyFn (hv.wk B)))
  have h := m.transport ht z (d:=w)
    (by simp only [first,disjoin,Expr.subst,Expr.sub_wk]; exact hw) a hs
  simp only [first,disjoin,Expr.subst,Expr.sub_wk] at h
  have j : Judges (Γ.bind B) (other (orderedPair x y)) (.univ 0) :=
    .trunc (.sum ((upTyped _).applyFn (a.wk B)) ((downTyped _).applyFn .here))
  have k := m.transport hv j (d:=transport 0 B t (first v) w (orderedPair x y) s)
    (by simp only [other,disjoin,Expr.subst,Expr.sub_wk]; exact h) b hr
  simp only [other,disjoin,Expr.subst,Expr.sub_wk] at k
  exact ⟨_, k.conv (.trunc (.sum (belowTyped hx hy) (belowTyped hd hc)))
    (.one (.two (unpackUp _ _) (unpackDown _ _)))⟩

/-- A single flat test and two ordinary parameter lists. The
readings only refer to the unreflected square, with no selected
comparison direction or proof of the order as input. -/
structure Sample (Γ : Env) (x y c d : Expr) where
  shape : Expr
  test : Expr
  cube : Expr
  left : List Expr
  right : List Expr
  same : left.length = right.length
  firstPoint : Point Γ left
  secondPoint : Point Γ right
  shapeTyped : Judges (Γ.lock flat) shape (.univ 0)
  testTyped : Judges (Γ.lock flat) test (shape.fn B)
  cubeTyped : Judges (Γ.lock flat) cube (cubes left.length shape)
  onLeft : ∃ z, Judges Γ z (.two .ident (.two .app test (value left cube)) (orderedPair x y))
  onRight : ∃ z, Judges Γ z (.two .ident (.two .app test (value right cube)) (orderedPair c d))

theorem comparisonAt (hx : Judges Γ x eye) (hy : Judges Γ y eye)
    (hc : Judges Γ c eye) (hd : Judges Γ d eye)
    (units : Units Γ) (sample : Sample Γ x y c d) (e : Tests units sample.shape) :
    ∃ h, Judges Γ h (disjoin (below x y) (below d c)) := by
  obtain ⟨w,hw⟩ := compareValues sample.firstPoint sample.secondPoint sample.same units
    sample.shapeTyped e sample.testTyped sample.cubeTyped
  obtain ⟨_,h⟩ := sample.onLeft
  obtain ⟨_,k⟩ := sample.onRight
  have z := sample.cubeTyped.fromLock
  rw [sample.same] at z
  exact readPair hx hy hc hd
    (sample.testTyped.fromLock.applyFn (valueTyped sample.firstPoint sample.cubeTyped.fromLock))
    (sample.testTyped.fromLock.applyFn (valueTyped sample.secondPoint z)) h k hw

structure Insertion (units : Units Γ) (x y u l : Expr) where
  fVertex : Expr
  gVertex : Expr
  fTyped : Judges Γ fVertex eye
  gTyped : Judges Γ gVertex eye
  atVertex : ∃ h, Judges Γ h (below fVertex gVertex)
  lower : Sample Γ x l fVertex (.basic .hi)
  upper : Sample Γ gVertex (.basic .lo) y u
  lowerTest : Tests units lower.shape
  upperTest : Tests units upper.shape

theorem Insertion.gapAt {units : Units Γ} (i : Insertion units x y u l)
    (hx : Judges Γ x eye) (hy : Judges Γ y eye) (hu : Judges Γ u eye) (hl : Judges Γ l eye) :
    gap Γ x y u l := by
  obtain ⟨k,hk⟩ := i.atVertex
  obtain ⟨t,ht⟩ := comparisonAt hx hl i.fTyped (.basic .hi) units i.lower i.lowerTest
  obtain ⟨v,hv⟩ := comparisonAt i.gTyped (.basic .lo) hy hu units i.upper i.upperTest
  exact ⟨_,_,k,t,v,i.fTyped,i.gTyped,hk,ht,hv⟩

theorem insertions (units : Units Γ) (hx : Judges Γ x eye) (hy : Judges Γ y eye)
    {p : List Expr} (hp : Point Γ p) (hu : Judges Γ u eye)
    (h : adjacent (fun t b => Nonempty (Insertion units x y t b)) u p) :
    adjacent (gap Γ x y) u p := by
  induction p generalizing u with
  | nil =>
    obtain ⟨z⟩ := h
    exact z.gapAt hx hy hu (.basic .lo)
  | cons i p ih =>
    obtain ⟨z⟩ := h.1
    exact ⟨z.gapAt hx hy hu hp.head, ih hp.tail hp.head h.2⟩

theorem vertexDetection (units : Units Γ) (hx : Judges Γ x eye) (hy : Judges Γ y eye)
    {p : List Expr} (hp : Point Γ p)
    (h : adjacent (fun t b => Nonempty (Insertion units x y t b)) (.basic .hi) p) :
    ∃ z, Judges Γ z (below x y) :=
  detect hx hy hp (insertions units hx hy hp (.basic .hi) h)

end RSTT.FlatParameters.Probes.Threshold
