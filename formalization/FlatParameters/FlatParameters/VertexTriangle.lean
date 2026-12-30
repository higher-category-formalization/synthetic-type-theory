import FlatParameters.VertexInsertion

/-! The two insertion slots on the walking edge are both witnessed
by the original sorted triangle. -/
namespace RSTT.FlatParameters.Probes.Threshold
open TT LICS.Mode Points Comparison
set_option maxRecDepth 26000
set_option maxHeartbeats 3400000
variable {Γ : Env} {x y i j f g q t s u v c d : Expr}

def edge (i : Expr) := Expr.bind .sigma eye (below (.var 0) (i.wk 0))
def triangle (i j t : Expr) := Expr.pack Triangle.shape i (.pack (edge i) j t)
def north (f : Expr) := Expr.bind .lam Triangle.shape
  (orderedPair (.two .app (f.wk 0) (Triangle.first (.var 0))) (Triangle.second (.var 0)))
def south (f : Expr) := Expr.bind .lam Triangle.shape
  (orderedPair (.two .app (f.wk 0) (Triangle.second (.var 0))) (Triangle.first (.var 0)))

theorem triangleTyped (hi : Judges Γ i eye) (hj : Judges Γ j eye)
    (ht : Judges Γ t (below j i)) : Judges Γ (triangle i j t) Triangle.shape := by
  have a : Judges Γ (edge i) (.univ 0) :=
    .sigma (.basic .interval) (belowTyped (Judges.here (a:=eye)) (hi.wk eye))
  have b : Judges Γ (.pack (edge i) j t) (edge i) := by
    refine .pack a hj ?_
    rw [← sub_replace,sub_below,sub_replace (i.wk 0),Expr.sub_wk]
    exact ht
  exact .pack (Triangle.shapeTyped Γ) hi b

theorem northTyped (hf : Judges Γ f (eye.fn eye)) :
    Judges Γ (north f) (Triangle.shape.fn B) := by
  have z := Judges.here (Γ:=Γ) (a:=Triangle.shape)
  exact .lam (Triangle.shapeTyped Γ) (pairTyped ((hf.wkFn Triangle.shape).applyFn (.fst z))
    (.fst (.snd z)))

theorem southTyped (hf : Judges Γ f (eye.fn eye)) :
    Judges Γ (south f) (Triangle.shape.fn B) := by
  have z := Judges.here (Γ:=Γ) (a:=Triangle.shape)
  exact .lam (Triangle.shapeTyped Γ) (pairTyped ((hf.wkFn Triangle.shape).applyFn (.fst (.snd z)))
    (.fst z))

theorem northBeta (i j t f : Expr) :
    Conv (.two .app (north f) (triangle i j t)) (orderedPair (.two .app f i) j) := by
  apply Conv.trans .beta
  simp only [orderedPair,Triangle.first,Triangle.second,Expr.subst,Expr.sub_wk]
  exact .pack (.refl _) (.two (.refl _) .fst) ((Conv.one Conv.snd).trans .fst)

theorem southBeta (i j t f : Expr) :
    Conv (.two .app (south f) (triangle i j t)) (orderedPair (.two .app f j) i) := by
  apply Conv.trans .beta
  simp only [orderedPair,Triangle.first,Triangle.second,Expr.subst,Expr.sub_wk]
  exact .pack (.refl _) (.two (.refl _) ((Conv.one Conv.snd).trans .fst)) .fst

theorem sortedValue (hq : Judges Γ q (Triangle.shape.fn B))
    (hz : Judges Γ s Triangle.shape) (hv : Judges Γ v B)
    (h : Conv (.two .app q s) v) :
    ∃ r, Judges Γ r (.two .ident
      (.two .app q (value [Triangle.first s, Triangle.second s] Triangle.ordering)) v) := by
  have p := (Triangle.retractionTyped Γ).app hz
  change Judges Γ _ (.two .ident s (Triangle.sortAt s)) at p
  have w := Triangle.sortAtTyped hz
  have t := (Triangle.shapeTyped Γ).reverse hz w p
  exact ⟨_, (hq.ap w hz t).conv (.ident (BTyped _) (hq.applyFn w) hv) (.two (.refl _) h)⟩

theorem trianglePoint (hz : Judges Γ s Triangle.shape) :
    Point Γ [Triangle.first s,Triangle.second s] := by
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl
  · exact .fst hz
  · exact .fst (.snd hz)

def sample (hq : Judges (Γ.lock flat) q (Triangle.shape.fn B))
    (hs : Judges Γ s Triangle.shape) (ht : Judges Γ t Triangle.shape)
    (hv : Judges Γ (orderedPair x y) B) (hw : Judges Γ (orderedPair c d) B)
    (p : Conv (.two .app q s) (orderedPair x y))
    (r : Conv (.two .app q t) (orderedPair c d)) : Sample Γ x y c d where
  shape := Triangle.shape
  test := q
  cube := Triangle.ordering
  left := [Triangle.first s,Triangle.second s]
  right := [Triangle.first t,Triangle.second t]
  same := rfl
  firstPoint := trianglePoint hs
  secondPoint := trianglePoint ht
  shapeTyped := Triangle.shapeTyped _
  testTyped := hq
  cubeTyped := Triangle.orderingTyped _
  onLeft := sortedValue hq.fromLock hs hv p
  onRight := sortedValue hq.fromLock ht hw r

end RSTT.FlatParameters.Probes.Threshold
